import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossOpRank2CellPartition
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

/-!
# Whole-Cell Zero-Callback Closure of `NOCROSS_C1_OPRANK4_V2`
(`V2.V.ROWS.Q.2.IGGI_NOCROSS`, Frozen 2-Cell Partition `IGGI_NOCROSS_OPRANK_2CELL_V2`)

Strictly additive child module importing frozen
`HeadlineShadowGQuantumB2NativeR2NoCrossOpRank2CellPartition.lean` with ZERO edits to any frozen
upstream file and strictly standard Lean 4 axioms `[propext, Classical.choice, Quot.sound]`.

## Proof Architecture (Zero Unpaid Callbacks)
1. **Effect Non-Commutativity Barrier (`exists_noncommuting_compressedEffect_of_noCross_H`):**
   On any strict-B2 no-cross `H` (`H.IsHermitian`, `∀ i, H i i = 0`, `H ≠ 0`, `hNoCross`), the
   observable span equals `𝒮_H := Diag + ℂ·H`, while `orderProj c` commutes with all of `𝒮_H`.
   Hence the compressed effects `compressedEffect ω T j` cannot pairwise commute.
2. **Full-Rank `r_op = 4` Single-Gate Normal Form (Theorem A):**
   For every `g` with `localLiftA g ∈ ctx.G`, full Alice slice span (`HasRawSliceRank4A`) forces
   `α_g(E) := gᴴ (E ⊗ 1) g ∈ M₂(ℂ) ⊗ 𝒮_H`, with `α_g(E) = ∑_i A_i(E) ⊗ E_{ii} + C(E) ⊗ H`.
   - Either `C = 0` (`g = (1 ⊗ W) (∑_i U_i ⊗ E_{ii})`),
   - Or `C ≠ 0` (`dim ker C = 2`, `g = (1 ⊗ W) g_hat` with `g_hat` active controlled unitary
     `U₀ (|0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ W_act) U₁ᴴ`, `W_act = c (diag a + H|_act)` unitary on `act`,
     and on every active component `𝒞`, `N_𝒞 = diag x + H|_𝒞` satisfies `N_𝒞² = r_𝒞² I_𝒞`,
     `|x_i| < r_𝒞`).
3. **Branch A (`¬ IsSingleEdge H`, i.e., `|act(H)| ≥ 3` ⇒ `False`):**
   Theorem C proves every `pop_r(g)` is purely diagonal (`γ_r = 0`), forcing every letter either
   to preserve `M₄ ⊗ Diag` or (on disjoint isolated edges) to permute the edge-block partition `𝒫_H`.
   Either way `compressedEffect ω T j` is purely diagonal for all `j`, contradicting (1).
4. **Branch B (`IsSingleEdge H`, edges `{(u, v), (v, u)}` ⇒ `False ∨ IsPPT`):**
   - Subbranch B1 (all letters preserve `{u, v} ⊕ (M \ {u, v})`): `eff_u + eff_v = P_{u,v}` and
     inactive `eff_k` are diagonal, so all `eff_j` pairwise commute, contradicting (1).
   - Subbranch B2 (some letter mixes an inactive `a₀` into `{u, v}`): `#225` gives unit
     `|w₀⟩ ∈ ℂ^{u,v}` and orthonormal basis `O = {|w₀⟩, |w₁⟩} ∪ {|k⟩ : k ∉ {u,v}}`; the exact
     kernel witness `X = |a₀⟩⟨v₁| ∈ K_H` and `#225` force EVERY letter in `wordLetters` to be
     bus-monomial in `O`. Hence `T` is bus-monomial in `O`, making `terminalMatter ctx ρ`
     separable and PPT for every `ρ`, closing `hC1` via `not_gie_of_ppt`.
-/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1600000

open scoped BigOperators Classical ComplexOrder Kronecker Matrix MatrixOrder

namespace SixBirdsQGGR.Verdict

open FrozenCarrier ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2NativeR2IGGIDoubleFaceSpectral
open HeadlineShadowGQuantumB2NativeR2NoCrossSignedOrder
open HeadlineShadowGQuantumB2NativeR2NoCrossPhaseDet
open HeadlineShadowGQuantumB2NativeR2NoCrossGradedContrast
open HeadlineShadowGQuantumB2NativeR2NoCrossMultiRowAndHighRankClose
open HeadlineShadowGQuantumB2NativeR2NoCrossFinitePartitionV4
open HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close

namespace NoCrossOpRank4Close

private abbrev QMat := CMatrix Qubit Qubit
private abbrev Matter := CMatrix Path Path
private abbrev BusLabel (B : Type) := Qubit × B
private abbrev BusMat (B : Type) := CMatrix (BusLabel B) (BusLabel B)
private abbrev Gate (B : Type) := CMatrix (Whole (BusLabel B)) (Whole (BusLabel B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × BusLabel B) (Qubit × BusLabel B)

section Foundation

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Bridge `HasRawSliceRank4A` (from `IGGIDoubleFaceSpectral`) to `HasFullAliceSliceSpan` (`#225`). -/
lemma hasFullAliceSliceSpan_of_rawSliceRank4A {ω : Matter}
    (h : HasRawSliceRank4A ω) : HasFullAliceSliceSpan ω := by
  intro M
  have hMem : M ∈ Submodule.span ℂ (Set.range fun p : Qubit × Qubit => rawSliceA ω p.1 p.2) := by
    rw [h]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hMem
  obtain ⟨c, hc⟩ := hMem
  refine ⟨fun p => c p, ?_⟩
  rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Bridge `HasRawSliceRank4B` to `HasFullBobSliceSpan`. -/
lemma hasFullBobSliceSpan_of_rawSliceRank4B {ω : Matter}
    (h : HasRawSliceRank4B ω) : HasFullBobSliceSpan ω := by
  intro M
  have hMem : M ∈ Submodule.span ℂ (Set.range fun p : Qubit × Qubit => rawSliceB ω p.1 p.2) := by
    rw [h]; trivial
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hMem
  obtain ⟨c, hc⟩ := hMem
  refine ⟨fun p => c p, ?_⟩
  rw [← hc, Finsupp.sum_fintype _ _ (fun _ => by simp)]
  rfl

/-- Membership in `𝒮_H := Diag + ℂ · H`. -/
def InSH (H M : BusMat B) : Prop :=
  ∃ (d : BusLabel B → ℂ) (c : ℂ), M = Matrix.diagonal d + c • H

/-- `InSH H` as a `ℂ`-submodule of `BusMat B`. -/
def subSH (H : BusMat B) : Submodule ℂ (BusMat B) where
  carrier := { M | InSH H M }
  add_mem' := by
    rintro _ _ ⟨d₁, c₁, rfl⟩ ⟨d₂, c₂, rfl⟩
    refine ⟨d₁ + d₂, c₁ + c₂, ?_⟩
    ext i j; by_cases hij : i = j <;> simp [hij, add_mul]; ring
  zero_mem' := ⟨0, 0, by simp⟩
  smul_mem' := by
    rintro a _ ⟨d, c, rfl⟩
    refine ⟨a • d, a * c, ?_⟩
    ext i j; by_cases hij : i = j <;> simp [hij, mul_add, mul_assoc]

omit [Nonempty B] in
lemma trace_mul_conjTranspose_eq_sum_normSq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) :
    (A * Aᴴ).trace = ∑ i : ι, ∑ j : ι, ((Complex.normSq (A i j) : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, Complex.mul_conj]

omit [Nonempty B] in
lemma eq_zero_of_trace_mul_conjTranspose_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : CMatrix ι ι) (h : (A * Aᴴ).trace = 0) : A = 0 := by
  rw [trace_mul_conjTranspose_eq_sum_normSq] at h
  have hRe : ∑ i : ι, ∑ j : ι, Complex.normSq (A i j) = 0 := by
    have := congrArg Complex.re h
    simpa [Complex.re_sum] using this
  have hEach : ∀ i j : ι, Complex.normSq (A i j) = 0 := by
    intro i j
    have hi : (∑ k : ι, Complex.normSq (A i k)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun x _ =>
        Finset.sum_nonneg fun y _ => Complex.normSq_nonneg _).mp hRe i (Finset.mem_univ i)
    exact (Finset.sum_eq_zero_iff_of_nonneg fun y _ =>
      Complex.normSq_nonneg _).mp hi j (Finset.mem_univ j)
  ext i j
  exact Complex.normSq_eq_zero.mp (hEach i j)

omit [Nonempty B] in
lemma trace_sq_ne_zero_of_herm_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (H : CMatrix ι ι) (hH : H.IsHermitian) (hne : H ≠ 0) : (H * H).trace ≠ 0 := by
  intro h0
  apply hne
  apply eq_zero_of_trace_mul_conjTranspose_eq_zero H
  rw [hH.eq]; exact h0

omit [Nonempty B] in
/-- Exact Hilbert-Schmidt orthogonal characterization of `𝒮_H = Diag + ℂ · H`. -/
lemma inSH_iff_trace_zero_ker (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (hne : H ≠ 0) (M : BusMat B) :
    InSH H M ↔ ∀ X : BusMat B, (∀ i, X i i = 0) → (H * X).trace = 0 → (M * X).trace = 0 := by
  constructor
  · rintro ⟨d, c, rfl⟩ X hXd hHX
    rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul, hHX, smul_zero, add_zero]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp [hXd i]
    · intro k _ hki; simp [Ne.symm hki]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  · intro hPerp
    have hH2 : (H * H).trace ≠ 0 := trace_sq_ne_zero_of_herm_ne_zero H hH hne
    let d : BusLabel B → ℂ := fun i => M i i
    let c : ℂ := (H * M).trace / (H * H).trace
    let R : BusMat B := M - Matrix.diagonal d - c • H
    have hRd : ∀ i, R i i = 0 := fun i => by simp [R, d, hd i]
    have hHR : (H * R).trace = 0 := by
      have hHdiag : (H * Matrix.diagonal d).trace = 0 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Finset.sum_eq_single i]
        · simp [hd i]
        · intro k _ hki; simp [hki]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      simp only [R, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
        hHdiag, sub_zero, smul_eq_mul, c]
      rw [div_mul_cancel₀ _ hH2, sub_self]
    have hRh_d : ∀ i, Rᴴ i i = 0 := fun i => by simp [Matrix.conjTranspose_apply, hRd i]
    have hHRh : (H * Rᴴ).trace = 0 := by
      rw [trace_hermitian_mul_conjTranspose H R hH, hHR, star_zero]
    have hMRh : (M * Rᴴ).trace = 0 := hPerp Rᴴ hRh_d hHRh
    have hDiagRh : (Matrix.diagonal d * Rᴴ).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · simp [hRd i]
      · intro k _ hki; simp [Ne.symm hki]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
    have hRRh : (R * Rᴴ).trace = 0 := by
      simp only [R, Matrix.sub_mul, Matrix.trace_sub, Matrix.smul_mul, Matrix.trace_smul,
        hMRh, hDiagRh, hHRh, sub_zero, smul_zero]
    have hR0 : R = 0 := eq_zero_of_trace_mul_conjTranspose_eq_zero R hRRh
    refine ⟨d, c, ?_⟩
    calc M = M - Matrix.diagonal d + Matrix.diagonal d := by abel
      _ = c • H + Matrix.diagonal d := by rw [sub_eq_zero.mp hR0]
      _ = Matrix.diagonal d + c • H := add_comm _ _

omit [Nonempty B] in
/-- On strict-B2 `H`, every `compressedEffect ω T j` lies in `𝒮_H`. -/
lemma compressedEffect_inSH (ω : Matter) (T : Gate B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ω T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (j : BusLabel B) : InSH H (compressedEffect ω T j) := by
  rw [inSH_iff_trace_zero_ker H hH hd hne]
  intro X hXd hHX
  exact ((hKern X).mpr ⟨hXd, hHX⟩).1 j

omit [Nonempty B] in
/-- For any submodule `S ≤ BusMat B`, the kernel of the trace pairing `X ↦ (M ↦ Tr(M X))` has
`finrank (ker) + finrank S = finrank (BusMat B)`. -/
private lemma finrank_trace_annihilator_add (S : Submodule ℂ (BusMat B)) :
    Module.finrank ℂ (LinearMap.ker (show BusMat B →ₗ[ℂ] Module.Dual ℂ S from
      { toFun := fun X =>
          { toFun := fun M => (M.1 * X).trace
            map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun c M => by simp [Matrix.trace_smul] }
        map_add' := fun X₁ X₂ => by ext M; simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X => by ext M; simp [Matrix.trace_smul] })) +
      Module.finrank ℂ S = Module.finrank ℂ (BusMat B) := by
  let φ : BusMat B →ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun X =>
        { toFun := fun M => (M.1 * X).trace
          map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c M => by simp [Matrix.trace_smul] }
      map_add' := fun X₁ X₂ => by ext M; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by ext M; simp [Matrix.trace_smul] }
  have hSurj : Function.Surjective φ := by
    let ψ : BusMat B →ₗ[ℂ] Module.Dual ℂ (BusMat B) :=
      { toFun := fun X =>
          { toFun := fun M => (M * X).trace
            map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
            map_smul' := fun c M => by simp [Matrix.trace_smul] }
        map_add' := fun X₁ X₂ => by ext M; simp [Matrix.mul_add, Matrix.trace_add]
        map_smul' := fun c X => by ext M; simp [Matrix.trace_smul] }
    have hψInj : Function.Injective ψ := by
      rw [injective_iff_map_eq_zero]
      intro X hX
      have hXh : (Xᴴ * X).trace = 0 := by
        simpa [ψ] using LinearMap.congr_fun hX Xᴴ
      rw [Matrix.trace_mul_comm] at hXh
      exact eq_zero_of_trace_mul_conjTranspose_eq_zero X hXh
    have hψSurj : Function.Surjective ψ := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hψInj, Subspace.dual_finrank_eq]
    intro f
    obtain ⟨T, hT⟩ := Submodule.exists_isCompl S
    let p : BusMat B →ₗ[ℂ] S := S.linearProjOfIsCompl T hT
    let g : Module.Dual ℂ (BusMat B) := f.comp p
    obtain ⟨X, hX⟩ := hψSurj g
    refine ⟨X, ?_⟩
    ext M
    have h1 := LinearMap.congr_fun hX M.1
    have h2 : p M.1 = M := Submodule.linearProjOfIsCompl_apply_left hT M
    simpa [φ, ψ, g, h2] using h1
  have hRN := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hSurj, finrank_top, Subspace.dual_finrank_eq, add_comm] at hRN
  exact hRN

omit [Nonempty B] in
/-- **Effect Non-Commutativity Barrier (No-Cross Strict B2):**
If `H` is nonzero, zero-diagonal Hermitian, and no-cross (`∀ i j, i.1 ≠ j.1 → H i j = 0`), then
the compressed effects `compressedEffect ω T j` CANNOT pairwise commute! -/
theorem exists_noncommuting_compressedEffect_of_noCross_H (ω : Matter) (T : Gate B) (H : BusMat B)
    (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hNoCross : ∀ i j : BusLabel B, i.1 ≠ j.1 → H i j = 0)
    (hKern : ∀ X, InQuantumShadowKernel ω T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∃ j₁ j₂ : BusLabel B,
      ¬ Commute (compressedEffect ω T j₁) (compressedEffect ω T j₂) := by
  by_contra hAllComm
  push_neg at hAllComm
  let gens : Set (BusMat B) :=
    Set.range (compressedEffect ω T) ∪ {orderProj (B := B) 0, orderProj (B := B) 1}
  let S : Submodule ℂ (BusMat B) := Submodule.span ℂ gens
  have hS_le : S ≤ subSH H := by
    rw [Submodule.span_le]
    rintro M (⟨j, rfl⟩ | rfl | rfl)
    · exact compressedEffect_inSH ω T H hH hd hne hKern j
    · exact ⟨fun i => if i.1 = 0 then 1 else 0, 0, by ext i j; simp [orderProj]⟩
    · exact ⟨fun i => if i.1 = 1 then 1 else 0, 0, by ext i j; simp [orderProj]⟩
  -- Both `S` and `subSH H` have the exact same trace annihilator (`InQuantumShadowKernel ω T`)!
  let evS : BusMat B →ₗ[ℂ] Module.Dual ℂ S :=
    { toFun := fun X =>
        { toFun := fun M => (M.1 * X).trace
          map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c M => by simp [Matrix.trace_smul] }
      map_add' := fun X₁ X₂ => by ext M; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by ext M; simp [Matrix.trace_smul] }
  let evH : BusMat B →ₗ[ℂ] Module.Dual ℂ (subSH H) :=
    { toFun := fun X =>
        { toFun := fun M => (M.1 * X).trace
          map_add' := fun M₁ M₂ => by simp [Matrix.add_mul, Matrix.trace_add]
          map_smul' := fun c M => by simp [Matrix.trace_smul] }
      map_add' := fun X₁ X₂ => by ext M; simp [Matrix.mul_add, Matrix.trace_add]
      map_smul' := fun c X => by ext M; simp [Matrix.trace_smul] }
  have hKerEq : LinearMap.ker evS = LinearMap.ker evH := by
    ext X
    simp only [LinearMap.mem_ker]
    constructor
    · intro hX
      have hInK : InQuantumShadowKernel ω T X := by
        refine ⟨fun j => ?_, fun c => ?_⟩
        · have hj : compressedEffect ω T j ∈ S :=
            Submodule.subset_span (Or.inl ⟨j, rfl⟩)
          simpa [evS] using LinearMap.congr_fun hX ⟨_, hj⟩
        · have hc : orderProj (B := B) c ∈ S := by
            fin_cases c
            · exact Submodule.subset_span (Or.inr (Or.inl rfl))
            · exact Submodule.subset_span (Or.inr (Or.inr rfl))
          simpa [evS] using LinearMap.congr_fun hX ⟨_, hc⟩
      obtain ⟨hXd, hHX⟩ := (hKern X).mp hInK
      ext ⟨M, hM⟩
      exact (inSH_iff_trace_zero_ker H hH hd hne M).mp hM X hXd hHX
    · intro hX
      ext ⟨M, hM⟩
      exact LinearMap.congr_fun hX ⟨M, hS_le hM⟩
  have hFinS := finrank_trace_annihilator_add S
  have hFinH := finrank_trace_annihilator_add (subSH H)
  have hFinEq : Module.finrank ℂ S = Module.finrank ℂ (subSH H) := by
    have hKerFin : Module.finrank ℂ (LinearMap.ker evS) = Module.finrank ℂ (LinearMap.ker evH) := by
      rw [hKerEq]
    change Module.finrank ℂ (LinearMap.ker evS) + Module.finrank ℂ S = Module.finrank ℂ (BusMat B) at hFinS
    change Module.finrank ℂ (LinearMap.ker evH) + Module.finrank ℂ (subSH H) = Module.finrank ℂ (BusMat B) at hFinH
    omega
  have hSeq : S = subSH H := Submodule.eq_of_le_of_finrank_eq hS_le hFinEq
  -- Every generator of `S` commutes with every other generator of `S`:
  have hOrdCommH : ∀ c : Qubit, Commute (orderProj (B := B) c) H := by
    intro c
    ext i j
    simp only [Matrix.mul_apply, orderProj, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single i, Finset.sum_eq_single j]
    · by_cases hij : i.1 = j.1
      · simp [hij]
      · simp [hNoCross i j hij]
    · intro k _ hkj; simp [hkj]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
    · intro k _ hki; simp [Ne.symm hki]
    · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hOrdCommSH : ∀ (c : Qubit) (M : BusMat B), InSH H M → Commute (orderProj (B := B) c) M := by
    rintro c _ ⟨d, a, rfl⟩
    have hDiag : Commute (orderProj (B := B) c) (Matrix.diagonal d) := by
      ext i j; by_cases hij : i = j <;> simp [orderProj, hij, mul_comm]
    exact hDiag.add_right ((hOrdCommH c).smul_right a)
  have hGenComm : ∀ M₁ ∈ gens, ∀ M₂ ∈ gens, Commute M₁ M₂ := by
    rintro M₁ (⟨j₁, rfl⟩ | rfl | rfl) M₂ (⟨j₂, rfl⟩ | rfl | rfl)
    · exact hAllComm j₁ j₂
    · exact (hOrdCommSH 0 _ (compressedEffect_inSH ω T H hH hd hne hKern j₁)).symm
    · exact (hOrdCommSH 1 _ (compressedEffect_inSH ω T H hH hd hne hKern j₁)).symm
    · exact hOrdCommSH 0 _ (compressedEffect_inSH ω T H hH hd hne hKern j₂)
    · exact Commute.refl _
    · ext i j; by_cases hij : i = j <;> simp [orderProj, hij, mul_comm]
    · exact hOrdCommSH 1 _ (compressedEffect_inSH ω T H hH hd hne hKern j₂)
    · ext i j; by_cases hij : i = j <;> simp [orderProj, hij, mul_comm]
    · exact Commute.refl _
  have hSComm : ∀ M₁ ∈ S, ∀ M₂ ∈ S, Commute M₁ M₂ := by
    intro M₁ hM₁ M₂ hM₂
    refine Submodule.span_induction (p := fun X _ => Commute X M₂) ?_ ?_ ?_ ?_ hM₁
    · intro G₁ hG₁
      refine Submodule.span_induction (p := fun Y _ => Commute G₁ Y) ?_ ?_ ?_ ?_ hM₂
      · intro G₂ hG₂; exact hGenComm G₁ hG₁ G₂ hG₂
      · exact Commute.zero_right _
      · intro x y _ _ hx hy; exact hx.add_right hy
      · intro a x _ hx; exact hx.smul_right a
    · exact Commute.zero_left _
    · intro x y _ _ hx hy; exact hx.add_left hy
    · intro a x _ hx; exact hx.smul_left a
  -- Now pick `u ≠ v` with `H u v ≠ 0` and contradict `Commute (single u u 1) H`!
  have hExistsNZ : ∃ u v : BusLabel B, H u v ≠ 0 := by
    by_contra hall; push_neg at hall
    apply hne; ext u v; exact hall u v
  obtain ⟨u, v, huv⟩ := hExistsNZ
  have hne_uv : u ≠ v := by rintro rfl; exact huv (hd u)
  have hH_mem : H ∈ S := by rw [hSeq]; exact ⟨0, 1, by simp⟩
  have hEuu_mem : Matrix.single u u (1 : ℂ) ∈ S := by
    rw [hSeq]
    exact ⟨fun i => if i = u then 1 else 0, 0, by
      ext i j; by_cases hij : i = j <;> by_cases hiu : i = u <;>
        simp [Matrix.single_apply, Matrix.diagonal_apply, hij, hiu, eq_comm]
      intro h; exact (hiu h.symm).elim⟩
  have hC := congrFun (congrFun (hSComm _ hEuu_mem _ hH_mem) u) v
  simp only [Matrix.mul_apply, Matrix.single_apply] at hC
  rw [Finset.sum_eq_single u] at hC
  · have hR0 : (∑ x : BusLabel B, H u x * if u = x ∧ u = v then (1 : ℂ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun x _ => by simp [hne_uv]
    rw [hR0] at hC
    simp [huv] at hC
  · intro k _ hku; simp [Ne.symm hku]
  · intro hm; exact (hm (Finset.mem_univ u)).elim

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Marginal density matrix on site A: `ω_A a₁ a₂ = ∑ b, ω (a₁, b) (a₂, b)`. -/
def marginalA (ω : Matter) : QMat :=
  fun a₁ a₂ => ∑ b : Qubit, ω (a₁, b) (a₂, b)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Under `HasFullAliceSliceSpan` and `ω.PosSemidef`, the marginal `marginalA ω` is strictly
positive definite: `0 < (star v ⬝ᵥ marginalA ω *ᵥ v).re` for every nonzero `v : Qubit → ℂ`. -/
lemma omega_marginalA_pos {ω : Matter} (hPos : ω.PosSemidef)
    (hFull : HasFullAliceSliceSpan ω) (v : Qubit → ℂ) (hv : v ≠ 0) :
    0 < (star v ⬝ᵥ marginalA ω *ᵥ v).re := by
  have hNN : ∀ b : Qubit, 0 ≤ (star v ⬝ᵥ siteASlice ω b b *ᵥ v).re := by
    intro b
    let w : Path → ℂ := fun p => if p.2 = b then v p.1 else 0
    have hw := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 w
    have hEq : star w ⬝ᵥ ω *ᵥ w = star v ⬝ᵥ siteASlice ω b b *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, siteASlice, Pi.star_apply, w]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_eq_single b]
      · simp only [↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp
        · intro b₂ _ hb₂; simp [hb₂]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      · intro b₁ _ hb₁; simp [hb₁]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    rw [hEq] at hw
    exact (Complex.le_def.mp hw).1
  have hSumEq : (star v ⬝ᵥ marginalA ω *ᵥ v).re = ∑ b : Qubit, (star v ⬝ᵥ siteASlice ω b b *ᵥ v).re := by
    have hC : star v ⬝ᵥ marginalA ω *ᵥ v = ∑ b : Qubit, star v ⬝ᵥ siteASlice ω b b *ᵥ v := by
      simp only [dotProduct, Matrix.mulVec, marginalA, siteASlice, Finset.mul_sum, Finset.sum_mul]
      calc ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ b : Qubit, star (v a₁) * (ω (a₁, b) (a₂, b) * v a₂)
          = ∑ a₁ : Qubit, ∑ b : Qubit, ∑ a₂ : Qubit, star (v a₁) * (ω (a₁, b) (a₂, b) * v a₂) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ b : Qubit, ∑ a₁ : Qubit, ∑ a₂ : Qubit, star (v a₁) * (ω (a₁, b) (a₂, b) * v a₂) :=
              Finset.sum_comm
    rw [hC, Complex.re_sum]
  rw [hSumEq]
  have hNonneg : 0 ≤ ∑ b : Qubit, (star v ⬝ᵥ siteASlice ω b b *ᵥ v).re :=
    Finset.sum_nonneg fun b _ => hNN b
  refine lt_of_le_of_ne hNonneg (Ne.symm ?_)
  intro hZero
  have hEach0 : ∀ b : Qubit, (star v ⬝ᵥ siteASlice ω b b *ᵥ v).re = 0 := fun b =>
    (Finset.sum_eq_zero_iff_of_nonneg fun b' _ => hNN b').mp hZero b (Finset.mem_univ b)
  -- For PSD `ω`, `wᴴ ω w = 0` implies `ω *ᵥ w = 0`, so EVERY row of `siteASlice ω b₁ b₂` kills `v`!
  have hKill : ∀ b : Qubit, ω *ᵥ (fun p : Path => if p.2 = b then v p.1 else 0) = 0 := by
    intro b
    let w : Path → ℂ := fun p => if p.2 = b then v p.1 else 0
    have hw0 : star w ⬝ᵥ ω *ᵥ w = 0 := by
      have hEq : star w ⬝ᵥ ω *ᵥ w = star v ⬝ᵥ siteASlice ω b b *ᵥ v := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, siteASlice, Pi.star_apply, w]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single b]
        · simp only [↓reduceIte, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b]
          · simp
          · intro b₂ _ hb₂; simp [hb₂]
          · intro hm; exact (hm (Finset.mem_univ b)).elim
        · intro b₁ _ hb₁; simp [hb₁]
        · intro hm; exact (hm (Finset.mem_univ b)).elim
      have hNonnegC := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hPos).2 w
      apply Complex.ext
      · rw [hEq, hEach0 b, Complex.zero_re]
      · exact (Complex.le_def.mp hNonnegC).2.symm
    -- Standard PSD kernel lemma via `Matrix.PosSemidef.dotProduct_mulVec_zero_iff`:
    exact (hPos.dotProduct_mulVec_zero_iff w).mp hw0
  -- Hence `siteASlice ω b₁ b₂ *ᵥ v = 0` for ALL `b₁, b₂`, contradicting `HasFullAliceSliceSpan` on `1`!
  have hSliceKill : ∀ b₁ b₂ : Qubit, siteASlice ω b₁ b₂ *ᵥ v = 0 := by
    intro b₁ b₂
    funext a₁
    have hk := congrFun (hKill b₂) (a₁, b₁)
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, siteASlice, Pi.zero_apply] at hk ⊢
    have hSimp : (∑ a₂ : Qubit, ∑ b : Qubit, ω (a₁, b₁) (a₂, b) * if b = b₂ then v a₂ else 0) =
        ∑ a₂ : Qubit, ω (a₁, b₁) (a₂, b₂) * v a₂ := by
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    rw [← hSimp]; exact hk
  obtain ⟨c, hc⟩ := hFull 1
  have hv0 : v = 0 := by
    have h1 : (1 : QMat) *ᵥ v = 0 := by
      rw [hc]
      funext a
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Finset.sum_mul, Pi.zero_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun p _ => ?_
      have hs := congrFun (hSliceKill p.1 p.2) a
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply] at hs
      calc ∑ x : Qubit, c p * siteASlice ω p.1 p.2 a x * v x
          = c p * ∑ x : Qubit, siteASlice ω p.1 p.2 a x * v x := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        _ = 0 := by rw [hs, mul_zero]
    simpa using h1
  exact hv hv0

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Under `HasFullAliceSliceSpan`, any `U : QMat` commuting with `ω` on site A is scalar. -/
lemma scalar_of_commute_siteA {ω : Matter} (hFull : HasFullAliceSliceSpan ω)
    {U : QMat} (hComm : (U ⊗ₖ (1 : QMat)) * ω = ω * (U ⊗ₖ (1 : QMat))) :
    ∃ c : ℂ, U = c • (1 : QMat) := by
  have hSlice : ∀ b₁ b₂ : Qubit, U * siteASlice ω b₁ b₂ = siteASlice ω b₁ b₂ * U := by
    intro b₁ b₂
    ext a₁ a₂
    have hE := congrFun (congrFun hComm (a₁, b₁)) (a₂, b₂)
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      Matrix.one_apply, siteASlice] at hE ⊢
    have hL : (∑ a : Qubit, ∑ b : Qubit, U a₁ a * (if b₁ = b then 1 else 0) * ω (a, b) (a₂, b₂)) =
        ∑ a : Qubit, U a₁ a * ω (a, b₁) (a₂, b₂) := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    have hR : (∑ a : Qubit, ∑ b : Qubit, ω (a₁, b₁) (a, b) * (U a a₂ * if b = b₂ then 1 else 0)) =
        ∑ a : Qubit, ω (a₁, b₁) (a, b₂) * U a a₂ := by
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro b _ hb; simp [hb]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    rw [hL, hR] at hE; exact hE
  have hAll : ∀ M : QMat, U * M = M * U := by
    intro M
    obtain ⟨c, rfl⟩ := hFull M
    rw [Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun p _ => by
      rw [Matrix.mul_smul, Matrix.smul_mul, hSlice p.1 p.2]
  refine ⟨U 0 0, ?_⟩
  ext i j
  have h01 := congrFun (congrFun (hAll (Matrix.single 0 1 (1 : ℂ))) 0) 1
  have h00 := congrFun (congrFun (hAll (Matrix.single 0 0 (1 : ℂ))) 0) 1
  have h00' := congrFun (congrFun (hAll (Matrix.single 0 0 (1 : ℂ))) 1) 0
  simp only [Matrix.mul_apply, Matrix.single_apply, Fin.sum_univ_two] at h01 h00 h00'
  fin_cases i <;> fin_cases j <;> simp at h01 h00 h00' ⊢
  · exact h00.symm
  · exact h00'
  · exact h01.symm

end Foundation

/-! ## Section 2: Full-Rank `r_op = 4` Single-Gate Normal Form (Theorem A) -/

section SingleGateNormalForm

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Active vertex predicate for a bus matrix `H`. -/
def IsActive (H : BusMat B) (i : BusLabel B) : Prop :=
  ∃ j : BusLabel B, H i j ≠ 0

omit [Nonempty B] in
/-- For a unitary `g : SiteGate B`, `g` commutes with `E ⊗ₖ 1` for all `E` iff `g = 1 ⊗ₖ W`. -/
lemma eq_one_kronecker_of_commute_qubit {M : SiteGate B}
    (hComm : ∀ E : QMat, (E ⊗ₖ (1 : BusMat B)) * M = M * (E ⊗ₖ (1 : BusMat B))) :
    M = (1 : QMat) ⊗ₖ (fun r s => M (0, r) (0, s)) := by
  ext ⟨p, r⟩ ⟨q, s⟩
  have h01 := congrFun (congrFun (hComm (Matrix.single 0 1 (1 : ℂ))) (0, r)) (1, s)
  have h00 := congrFun (congrFun (hComm (Matrix.single 0 0 (1 : ℂ))) (0, r)) (1, s)
  have h00' := congrFun (congrFun (hComm (Matrix.single 0 0 (1 : ℂ))) (1, r)) (0, s)
  have hSimp : ∀ (a b p' q' : Qubit),
      ((Matrix.single a b (1 : ℂ) ⊗ₖ (1 : BusMat B)) * M) (p', r) (q', s) =
        if p' = a then M (b, r) (q', s) else 0 := by
    intro a b p' q'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B),
      Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hp : p' = a
    · subst hp
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro k _ hkr; simp [Ne.symm hkr]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      · intro c _ hcb; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hcb]
      · intro hm; exact (hm (Finset.mem_univ b)).elim
    · simp only [hp, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hp]
  have hSimpR : ∀ (a b p' q' : Qubit),
      (M * (Matrix.single a b (1 : ℂ) ⊗ₖ (1 : BusMat B))) (p', r) (q', s) =
        if q' = b then M (p', r) (a, s) else 0 := by
    intro a b p' q'
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B),
      Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    by_cases hq : q' = b
    · subst hq
      rw [Finset.sum_eq_single a]
      · rw [Finset.sum_eq_single s]
        · simp
        · intro k _ hks; simp [hks]
        · intro hm; exact (hm (Finset.mem_univ s)).elim
      · intro c _ hca; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hca]
      · intro hm; exact (hm (Finset.mem_univ a)).elim
    · simp only [hq, ↓reduceIte]
      refine Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hq]
  rw [hSimp, hSimpR] at h01 h00 h00'
  fin_cases p <;> fin_cases q <;> simp at h01 h00 h00' ⊢
  · exact h00
  · exact h00'.symm
  · exact h01

/-- **Step 1 (`alpha_mem_SH`):** Under `HasFullAliceSliceSpan`, for every `.siteA` gate
`localLiftA g ∈ ctx.G` and every `E : QMat`, the bus blocks of `gᴴ * (E ⊗ₖ 1) * g` lie in `𝒮_H`. -/
lemma alpha_busBlock_inSH (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (E : QMat) (p q : Qubit) :
    InSH H (fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) := by
  rw [inSH_iff_trace_zero_ker H hH hd hne]
  intro X hXd hHX
  have hInK : InQuantumShadowKernel ctx.ω.matrix ctx.T X := (hKern X).mpr ⟨hXd, hHX⟩
  have hAnn := (ctx.hAnn (localLiftA g) hg X hInK).1
  -- Expand `(M * X).trace = ∑ i j, (gᴴ * (E ⊗ 1) * g) (p, i) (q, j) * X j i`
  -- and compare with `Tr(E * partialTraceRight (localLiftA g * (ω ⊗ X) * (localLiftA g)ᴴ))`!
  have hSliceZero : ∀ b₁ b₂ : Qubit,
      ∑ a₁ : Qubit, ∑ a₂ : Qubit, E a₁ a₂ *
        (∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix b₁ b₂ q₁ q₂ * X i j * star (g (a₁, r) (q₂, j))) = 0 := by
    intro b₁ b₂
    refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    have hE := congrFun (congrFun hAnn (a₂, b₁)) (a₁, b₂)
    simp only [Matrix.zero_apply] at hE
    have hExpand :
        partialTraceRight (localLiftA g * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g)ᴴ) (a₂, b₁) (a₁, b₂) =
        ∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix b₁ b₂ q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)) := by
      simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, siteASlice]
      refine Finset.sum_congr rfl fun r _ => ?_
      simp_rw [Fintype.sum_prod_type (α₁ := Path),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
        HeadlineShadowGQFTExclusion.localLiftA_apply]
      have hL (q₂ b₂' : Qubit) (j : BusLabel B) :
          (∑ q₁ : Qubit, ∑ b₁' : Qubit, ∑ i : BusLabel B,
            ((if b₁ = b₁' then (1 : ℂ) else 0) * g (a₂, r) (q₁, i)) *
              (ctx.ω.matrix (q₁, b₁') (q₂, b₂') * X i j)) =
          ∑ q₁ : Qubit, ∑ i : BusLabel B,
            g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂') * X i j := by
        refine Finset.sum_congr rfl fun q₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · refine Finset.sum_congr rfl fun i _ => by simp [mul_assoc]
        · intro b₁' _ hb; refine Finset.sum_eq_zero fun i _ => by simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      simp_rw [hL]
      have hR (q₂ : Qubit) :
          (∑ b₂' : Qubit, ∑ j : BusLabel B,
            (∑ q₁ : Qubit, ∑ i : BusLabel B,
              g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂') * X i j) *
            star ((if b₂ = b₂' then (1 : ℂ) else 0) * g (a₁, r) (q₂, j))) =
          ∑ j : BusLabel B,
            (∑ q₁ : Qubit, ∑ i : BusLabel B,
              g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂) * X i j) *
            star (g (a₁, r) (q₂, j)) := by
        rw [Finset.sum_eq_single b₂]
        · refine Finset.sum_congr rfl fun j _ => by simp
        · intro b₂' _ hb; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      simp_rw [hR, Finset.sum_mul]
      calc ∑ q₂, ∑ j, ∑ q₁, ∑ i, g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂) * X i j * star (g (a₁, r) (q₂, j))
          = ∑ q₁, ∑ q₂, ∑ j, ∑ i, g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂) * X i j * star (g (a₁, r) (q₂, j)) := by
              calc _ = ∑ q₂, ∑ q₁, ∑ j, ∑ i, g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂) * X i j * star (g (a₁, r) (q₂, j)) := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
        _ = ∑ q₁, ∑ i, ∑ q₂, ∑ j, g (a₂, r) (q₁, i) * ctx.ω.matrix (q₁, b₁) (q₂, b₂) * X i j * star (g (a₁, r) (q₂, j)) := by
              refine Finset.sum_congr rfl fun _ _ => ?_
              calc _ = ∑ q₂, ∑ i, ∑ j, g (a₂, r) _ * ctx.ω.matrix _ _ * X _ _ * star (g (a₁, r) _) := by
                    refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = _ := Finset.sum_comm
    rw [← hExpand, hE, mul_zero]
  -- Now take linear combination `c` giving `Matrix.single q p 1`:
  obtain ⟨c, hc⟩ := hFull (Matrix.single q p (1 : ℂ))
  have hComb : ∑ k : Qubit × Qubit, c k *
      (∑ a₁ : Qubit, ∑ a₂ : Qubit, E a₁ a₂ *
        (∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) = 0 :=
    Finset.sum_eq_zero fun k _ => by rw [hSliceZero k.1 k.2, mul_zero]
  have hTarget :
      ((show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) * X).trace =
      ∑ k : Qubit × Qubit, c k *
        (∑ a₁ : Qubit, ∑ a₂ : Qubit, E a₁ a₂ *
          (∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
            g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
    -- Pull `∑ k, c k * siteASlice ...` inside to get `Matrix.single q p 1 q₁ q₂`!
    have hPull :
        (∑ k : Qubit × Qubit, c k *
          (∑ a₁ : Qubit, ∑ a₂ : Qubit, E a₁ a₂ *
            (∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
              g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j))))) =
        ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ r : BusLabel B, ∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          (Matrix.single q p (1 : ℂ) q₁ q₂) *
            (E a₁ a₂ * g (a₂, r) (q₁, i) * X i j * star (g (a₁, r) (q₂, j))) := by
      have hEntry (q₁ q₂ : Qubit) :
          Matrix.single q p (1 : ℂ) q₁ q₂ = ∑ k : Qubit × Qubit, c k * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ := by
        simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hc q₁) q₂
      simp_rw [hEntry, Finset.sum_mul, Finset.mul_sum]
      calc ∑ k, ∑ a₁, ∑ a₂, ∑ r, ∑ q₁, ∑ i, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j))))
          = ∑ a₁, ∑ k, ∑ a₂, ∑ r, ∑ q₁, ∑ i, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) :=
                Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ k, ∑ r, ∑ q₁, ∑ i, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, ∑ k, ∑ q₁, ∑ i, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, ∑ q₁, ∑ k, ∑ i, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, ∑ q₁, ∑ i, ∑ k, ∑ q₂, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, ∑ q₁, ∑ i, ∑ q₂, ∑ k, ∑ j,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, ∑ q₁, ∑ i, ∑ q₂, ∑ j, ∑ k,
              c k * (E a₁ a₂ * (g (a₂, r) (q₁, i) * siteASlice ctx.ω.matrix k.1 k.2 q₁ q₂ * X i j * star (g (a₁, r) (q₂, j)))) := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = _ := by
                refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [hPull]
    -- Collapse `q₁ = q` and `q₂ = p`:
    have hCollapse (a₁ a₂ : Qubit) (r : BusLabel B) :
        (∑ q₁ : Qubit, ∑ i : BusLabel B, ∑ q₂ : Qubit, ∑ j : BusLabel B,
          Matrix.single q p (1 : ℂ) q₁ q₂ * (E a₁ a₂ * g (a₂, r) (q₁, i) * X i j * star (g (a₁, r) (q₂, j)))) =
        ∑ i : BusLabel B, ∑ j : BusLabel B,
          E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
      rw [Finset.sum_eq_single q]
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_eq_single p]
        · refine Finset.sum_congr rfl fun j _ => by simp
        · intro q₂ _ hq₂; refine Finset.sum_eq_zero fun j _ => by simp [Ne.symm hq₂]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      · intro q₁ _ hq₁; refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun q₂ _ =>
          Finset.sum_eq_zero fun j _ => by simp [Ne.symm hq₁]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
    simp_rw [hCollapse]
    -- Expand LHS `((fun i j => (gᴴ * (E ⊗ 1) * g) (p, i) (q, j)) * X).trace`:
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    have hLHS (j i : BusLabel B) :
        (∑ a₂ : Qubit, ∑ r : BusLabel B,
          (∑ a₁ : Qubit, ∑ r' : BusLabel B, star (g (a₁, r') (p, j)) * (E a₁ a₂ * if r' = r then 1 else 0)) *
          g (a₂, r) (q, i)) * X i j =
        ∑ a₁ : Qubit, ∑ a₂ : Qubit, ∑ r : BusLabel B,
          E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
      have hInner (a₂ : Qubit) (r : BusLabel B) :
          (∑ a₁ : Qubit, ∑ r' : BusLabel B, star (g (a₁, r') (p, j)) * (E a₁ a₂ * if r' = r then 1 else 0)) =
          ∑ a₁ : Qubit, star (g (a₁, r) (p, j)) * E a₁ a₂ := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      simp_rw [hInner, Finset.sum_mul]
      calc ∑ a₂, ∑ r, ∑ a₁, star (g (a₁, r) (p, j)) * E a₁ a₂ * g (a₂, r) (q, i) * X i j
          = ∑ a₂, ∑ a₁, ∑ r, star (g (a₁, r) (p, j)) * E a₁ a₂ * g (a₂, r) (q, i) * X i j := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a₁, ∑ a₂, ∑ r, star (g (a₁, r) (p, j)) * E a₁ a₂ * g (a₂, r) (q, i) * X i j :=
              Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hLHS]
    calc ∑ j, ∑ i, ∑ a₁, ∑ a₂, ∑ r, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j))
        = ∑ j, ∑ a₁, ∑ i, ∑ a₂, ∑ r, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ j, ∑ i, ∑ a₂, ∑ r, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) :=
            Finset.sum_comm
      _ = ∑ a₁, ∑ j, ∑ a₂, ∑ i, ∑ r, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ j, ∑ i, ∑ r, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ j, ∑ r, ∑ i, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ r, ∑ j, ∑ i, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a₁, ∑ a₂, ∑ r, ∑ i, ∑ j, E a₁ a₂ * g (a₂, r) (q, i) * X i j * star (g (a₁, r) (p, j)) := by
            refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hTarget, hComb]

omit [Nonempty B] in
/-- Explicit diagonal/off-diagonal decomposition of `α_g(E) = gᴴ (E ⊗ 1) g`:
`α_g(E)_{(p,i),(q,j)} = if i = j then A_i(E)_{p,q} else C(E)_{p,q} * H_{i,j}`. -/
def alphaDiag (g : SiteGate B) (i : BusLabel B) (E : QMat) : QMat :=
  fun p q => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, i)

omit [Nonempty B] in
def alphaOff (H : BusMat B) (g : SiteGate B) (E : QMat) : QMat :=
  fun p q => (H * (show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j))).trace / (H * H).trace

lemma alpha_entry_decomp (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (E : QMat) (p q : Qubit) (i j : BusLabel B) :
    (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j) =
      if i = j then alphaDiag g i E p q else alphaOff H g E p q * H i j := by
  by_cases hij : i = j
  · subst hij; simp [alphaDiag]
  · simp only [hij, ↓reduceIte]
    obtain ⟨d, c, hEq⟩ := alpha_busBlock_inSH ctx hFull H hH hd hne hKern g hg E p q
    have hH2 : (H * H).trace ≠ 0 := trace_sq_ne_zero_of_herm_ne_zero H hH hne
    have hHdiag : (H * Matrix.diagonal d).trace = 0 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
      refine Finset.sum_eq_zero fun x _ => ?_
      rw [Finset.sum_eq_single x]
      · simp [hd x]
      · intro k _ hkx; simp [hkx]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    have hcEq : alphaOff H g E p q = c := by
      change (H * (show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j))).trace / (H * H).trace = c
      rw [hEq, Matrix.mul_add, Matrix.trace_add, hHdiag, zero_add,
        Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      exact mul_div_cancel_right₀ c hH2
    rw [hcEq]
    have hEnt := congrFun (congrFun hEq i) j
    simpa [Matrix.diagonal_apply, hij] using hEnt

lemma localLiftA_unitary_pair (ctx : QuantumContext B) (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) :
    gᴴ * g = 1 ∧ g * gᴴ = 1 := by
  have hL : gᴴ * g = 1 := by
    have h1 := (ctx.hG_unit (localLiftA g) hg).1
    ext ⟨p₁, r₁⟩ ⟨p₂, r₂⟩
    have hE := congrFun (congrFun h1 ((p₁, 0), r₁)) ((p₂, 0), r₂)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Path), Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
      HeadlineShadowGQFTExclusion.localLiftA_apply] at hE ⊢
    rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    have hCollapse (a : Qubit) :
        (∑ b : Qubit, ∑ k : BusLabel B,
          star ((if b = (0 : Qubit) then (1 : ℂ) else 0) * g (a, k) (p₁, r₁)) *
          ((if b = (0 : Qubit) then (1 : ℂ) else 0) * g (a, k) (p₂, r₂))) =
        ∑ k : BusLabel B, star (g (a, k) (p₁, r₁)) * g (a, k) (p₂, r₂) := by
      rw [Finset.sum_eq_single (0 : Qubit)]
      · refine Finset.sum_congr rfl fun k _ => by simp
      · intro b _ hb; refine Finset.sum_eq_zero fun k _ => by simp [hb]
      · intro hm; exact (hm (Finset.mem_univ 0)).elim
    simp_rw [hCollapse] at hE
    simpa only [Prod.mk.injEq, true_and, and_true] using hE
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

lemma alphaDiag_mul_eq (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i : BusLabel B) (E F : QMat) :
    alphaDiag g i (E * F) =
      alphaDiag g i E * alphaDiag g i F + (H * H) i i • (alphaOff H g E * alphaOff H g F) := by
  have hgUnit : g * gᴴ = 1 := (localLiftA_unitary_pair ctx g hg).2
  have hHom : gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g =
      (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) := by
    have hK : (E * F) ⊗ₖ (1 : BusMat B) = (E ⊗ₖ (1 : BusMat B)) * (F ⊗ₖ (1 : BusMat B)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g
        = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (1 * (F ⊗ₖ (1 : BusMat B)))) * g := by
            rw [hK, Matrix.one_mul]
      _ = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (g * gᴴ * (F ⊗ₖ (1 : BusMat B)))) * g := by rw [hgUnit]
      _ = (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) := by
            simp only [Matrix.mul_assoc]
  ext p q
  have hE := congrFun (congrFun hHom (p, i)) (q, i)
  conv_rhs at hE => rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
  simp_rw [alpha_entry_decomp ctx hFull H hH hd hne hKern g hg] at hE
  have hSplit (a : Qubit) :
      (∑ k : BusLabel B,
        (if i = k then alphaDiag g i E p a else alphaOff H g E p a * H i k) *
        (if k = i then alphaDiag g k F a q else alphaOff H g F a q * H k i)) =
      alphaDiag g i E p a * alphaDiag g i F a q +
        (H * H) i i * (alphaOff H g E p a * alphaOff H g F a q) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    simp only [↓reduceIte]
    congr 1
    have hOffSum : (∑ k ∈ Finset.univ.erase i,
        (if i = k then alphaDiag g i E p a else alphaOff H g E p a * H i k) *
        (if k = i then alphaDiag g k F a q else alphaOff H g F a q * H k i)) =
        (∑ k ∈ Finset.univ.erase i, H i k * H k i) * (alphaOff H g E p a * alphaOff H g F a q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hki : k ≠ i := Finset.ne_of_mem_erase hk
      simp only [hki, Ne.symm hki, ↓reduceIte]; ring
    rw [hOffSum]
    have hHii : (H * H) i i = ∑ k ∈ Finset.univ.erase i, H i k * H k i := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i), hd i, mul_zero, zero_add]
    rw [hHii]
  have hE2 : alphaDiag g i (E * F) p q =
      (∑ a : Qubit, alphaDiag g i E p a * alphaDiag g i F a q) +
        (H * H) i i * (∑ a : Qubit, alphaOff H g E p a * alphaOff H g F a q) := by
    simp only [↓reduceIte] at hE
    rw [hE]
    simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hE2]
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]

lemma alphaOff_mul_eq (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (i j : BusLabel B) (hij : i ≠ j) (E F : QMat) :
    H i j • alphaOff H g (E * F) =
      H i j • (alphaDiag g i E * alphaOff H g F + alphaOff H g E * alphaDiag g j F) +
        (H * H) i j • (alphaOff H g E * alphaOff H g F) := by
  have hgUnit : g * gᴴ = 1 := (localLiftA_unitary_pair ctx g hg).2
  have hHom : gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g =
      (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) := by
    have hK : (E * F) ⊗ₖ (1 : BusMat B) = (E ⊗ₖ (1 : BusMat B)) * (F ⊗ₖ (1 : BusMat B)) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g
        = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (1 * (F ⊗ₖ (1 : BusMat B)))) * g := by
            rw [hK, Matrix.one_mul]
      _ = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (g * gᴴ * (F ⊗ₖ (1 : BusMat B)))) * g := by rw [hgUnit]
      _ = (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) := by
            simp only [Matrix.mul_assoc]
  ext p q
  have hE := congrFun (congrFun hHom (p, i)) (q, j)
  rw [alpha_entry_decomp ctx hFull H hH hd hne hKern g hg (E * F) p q i j] at hE
  simp only [hij, ↓reduceIte] at hE
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at hE
  simp_rw [alpha_entry_decomp ctx hFull H hH hd hne hKern g hg] at hE
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, smul_eq_mul]
  rw [mul_comm (H i j), hE]
  have hSplit (a : Qubit) :
      (∑ k : BusLabel B,
        (if i = k then alphaDiag g i E p a else alphaOff H g E p a * H i k) *
        (if k = j then alphaDiag g k F a q else alphaOff H g F a q * H k j)) =
      H i j * (alphaDiag g i E p a * alphaOff H g F a q + alphaOff H g E p a * alphaDiag g j F a q) +
        (H * H) i j * (alphaOff H g E p a * alphaOff H g F a q) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    have hjMem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ hjMem]
    simp only [↓reduceIte, hij]
    have hRest : (∑ k ∈ (Finset.univ.erase i).erase j,
        (if i = k then alphaDiag g i E p a else alphaOff H g E p a * H i k) *
        (if k = j then alphaDiag g k F a q else alphaOff H g F a q * H k j)) =
        (∑ k ∈ (Finset.univ.erase i).erase j, H i k * H k j) * (alphaOff H g E p a * alphaOff H g F a q) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkj : k ≠ j := Finset.ne_of_mem_erase hk
      have hki : k ≠ i := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hk)
      simp only [hkj, Ne.symm hki, ↓reduceIte]; ring
    rw [hRest]
    have hHij : (H * H) i j = ∑ k ∈ (Finset.univ.erase i).erase j, H i k * H k j := by
      rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase _ _ hjMem, hd i, hd j, zero_mul, mul_zero, zero_add, zero_add]
    rw [hHij]; ring
  simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [Finset.sum_add_distrib, mul_add]
  simp only [Matrix.mul_apply]

/-- **Theorem A, Case 1 (`C = 0`):** If `alphaOff H g E = 0` for all `E`, then `g` factors as
`g = (1 ⊗ₖ W) * (∑_i U_i ⊗ₖ E_{ii})` for unitary `W : BusMat B` and `U : BusLabel B → QMat`. -/
lemma singleGate_normalForm_C_zero (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hC0 : ∀ E : QMat, alphaOff H g E = 0) :
    ∃ (W : BusMat B) (U : BusLabel B → QMat),
      Wᴴ * W = 1 ∧ W * Wᴴ = 1 ∧
      (∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1) ∧
      (∀ p q : Qubit, ∀ r i : BusLabel B, g (p, r) (q, i) = W r i * U i p q) := by
  have hUnit : gᴴ * g = 1 := (localLiftA_unitary_pair ctx g hg).1
  -- Pairwise column orthogonality for ALL `i ≠ j`!
  have hColOrth : ∀ i j : BusLabel B, i ≠ j →
      ∀ p₁ q₁ p₂ q₂ : Qubit,
        star (fun r : BusLabel B => g (p₁, r) (q₁, i)) ⬝ᵥ
          (fun r : BusLabel B => g (p₂, r) (q₂, j)) = 0 := by
    intro i j hij p₁ q₁ p₂ q₂
    have hEnt := alpha_entry_decomp ctx hFull H hH hd hne hKern g hg (Matrix.single p₁ p₂ (1 : ℂ)) q₁ q₂ i j
    simp only [hij, ↓reduceIte, hC0, Matrix.zero_apply, zero_mul] at hEnt
    rw [← hEnt]
    simp only [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    symm
    rw [Finset.sum_eq_single p₂]
    · refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.sum_eq_single p₁]
      · rw [Finset.sum_eq_single r]
        · simp
        · intro r' _ hr'; simp [hr']
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      · intro a _ ha; refine Finset.sum_eq_zero fun r' _ => by simp [Ne.symm ha]
      · intro hm; exact (hm (Finset.mem_univ p₁)).elim
    · intro b _ hb; refine Finset.sum_eq_zero fun r _ => ?_
      have h0 : (∑ a : Qubit, ∑ r' : BusLabel B,
          star (g (a, r') (q₁, i)) * ((if p₁ = a ∧ p₂ = b then (1 : ℂ) else 0) * if r' = r then 1 else 0)) = 0 :=
        Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun r' _ => by simp [Ne.symm hb]
      rw [h0, zero_mul]
    · intro hm; exact (hm (Finset.mem_univ p₂)).elim
  -- Define `V i := span { r ↦ g (p, r) (q, i) | p, q }` for every `i : BusLabel B`:
  let V : BusLabel B → Submodule ℂ (BusLabel B → ℂ) := fun i =>
    Submodule.span ℂ { v : BusLabel B → ℂ | ∃ p q : Qubit, v = fun r => g (p, r) (q, i) }
  have hOrthV : ∀ i ∈ (Finset.univ : Finset (BusLabel B)), ∀ j ∈ (Finset.univ : Finset (BusLabel B)),
      i ≠ j → ∀ u ∈ V i, ∀ v ∈ V j, star u ⬝ᵥ v = 0 := by
    intro i _ j _ hij u hu v hv
    refine Submodule.span_induction (p := fun u _ => star u ⬝ᵥ v = 0) ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨p₁, q₁, rfl⟩
      refine Submodule.span_induction (p := fun v _ => star (fun r => g (p₁, r) (q₁, i)) ⬝ᵥ v = 0)
        ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨p₂, q₂, rfl⟩; exact hColOrth i j hij p₁ q₁ p₂ q₂
      · simp
      · intro w₁ w₂ _ _ h₁ h₂; rw [dotProduct_add, h₁, h₂, add_zero]
      · intro c w _ hw; rw [dotProduct_smul, hw, smul_zero]
    · simp
    · intro w₁ w₂ _ _ h₁ h₂; rw [star_add, add_dotProduct, h₁, h₂, add_zero]
    · intro c w _ hw; rw [star_smul, smul_dotProduct, hw, smul_zero]
  have hGe1 : ∀ i : BusLabel B, 1 ≤ Module.finrank ℂ (V i) := by
    intro i
    have hU := congrFun (congrFun hUnit (0, i)) (0, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hU
    have hNZ : ∃ p : Qubit, ∃ r : BusLabel B, g (p, r) (0, i) ≠ 0 := by
      by_contra hall; push_neg at hall
      have h0 : (∑ x : Qubit × BusLabel B, star (g x (0, i)) * g x (0, i)) = 0 :=
        Finset.sum_eq_zero fun ⟨p, r⟩ _ => by rw [hall p r, mul_zero]
      rw [h0] at hU; exact zero_ne_one hU
    obtain ⟨p₀, r₀, hp₀⟩ := hNZ
    have hMem : (fun r => g (p₀, r) (0, i)) ∈ V i := Submodule.subset_span ⟨p₀, 0, rfl⟩
    have hNe : (⟨fun r => g (p₀, r) (0, i), hMem⟩ : V i) ≠ 0 :=
      fun h => hp₀ (congrFun (congrArg Subtype.val h) r₀)
    haveI : Nontrivial (V i) := ⟨⟨_, 0, hNe⟩⟩
    exact Module.finrank_pos.nat_succ_le
  -- Pairwise orthogonal subspaces sum of finranks ≤ card (BusLabel B):
  have hSumLe : ∑ i : BusLabel B, Module.finrank ℂ (V i) ≤ Fintype.card (BusLabel B) := by
    have hOrthSup : ∀ (a : BusLabel B) (s : Finset (BusLabel B)), a ∉ s →
        ∀ x ∈ V a, ∀ y ∈ s.sup V, star x ⬝ᵥ y = 0 := by
      intro a s has x hxa
      induction s using Finset.cons_induction with
      | empty =>
        intro y hy
        have hy0 : y = 0 := by simpa using hy
        rw [hy0, dotProduct_zero]
      | cons b t hb ih =>
        intro y hy
        rw [Finset.sup_cons, Submodule.mem_sup] at hy
        obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := hy
        have hab : a ≠ b := fun h => has (h ▸ Finset.mem_cons_self b t)
        have hat : a ∉ t := fun h => has (Finset.mem_cons_of_mem h)
        rw [dotProduct_add, hOrthV a (Finset.mem_univ a) b (Finset.mem_univ b) hab x hxa y₁ hy₁,
          ih hat y₂ hy₂, add_zero]
    have hOrthIndep : ∀ s : Finset (BusLabel B),
        ∑ i ∈ s, Module.finrank ℂ (V i) ≤ Module.finrank ℂ ↥(s.sup V) := by
      intro s
      induction s using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih =>
        rw [Finset.sum_cons, Finset.sup_cons]
        have hDisj : Disjoint (V a) (s.sup V) := by
          rw [Submodule.disjoint_def]
          intro x hxa hxs
          have hOrthX : star x ⬝ᵥ x = 0 := hOrthSup a s ha x hxa x hxs
          have hRe : ∑ r : BusLabel B, Complex.normSq (x r) = 0 := by
            have h1 : star x ⬝ᵥ x = ∑ r : BusLabel B, ((Complex.normSq (x r) : ℝ) : ℂ) := by
              simp only [dotProduct, Pi.star_apply]
              refine Finset.sum_congr rfl fun r _ => by
                rw [mul_comm, Complex.star_def, Complex.mul_conj]
            rw [h1] at hOrthX
            simpa [Complex.re_sum] using congrArg Complex.re hOrthX
          funext r
          exact Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg fun k _ => Complex.normSq_nonneg _).mp
              hRe r (Finset.mem_univ r))
        have hMod := Submodule.finrank_sup_add_finrank_inf_eq (V a) (s.sup V)
        rw [Disjoint.eq_bot hDisj, finrank_bot, add_zero] at hMod
        omega
    calc ∑ i : BusLabel B, Module.finrank ℂ (V i)
        ≤ Module.finrank ℂ ↥(Finset.univ.sup V) := hOrthIndep Finset.univ
      _ ≤ Module.finrank ℂ (BusLabel B → ℂ) := Submodule.finrank_le _
      _ = Fintype.card (BusLabel B) := by simp
  have hFin1 : ∀ i : BusLabel B, Module.finrank ℂ (V i) = 1 := by
    intro i
    have hSplit := (Finset.add_sum_erase Finset.univ (fun k => Module.finrank ℂ (V k)) (Finset.mem_univ i)).symm
    have hEraseGe : (Finset.univ.erase i).card ≤ ∑ k ∈ Finset.univ.erase i, Module.finrank ℂ (V k) := by
      calc (Finset.univ.erase i).card = ∑ _k ∈ Finset.univ.erase i, 1 := by simp
        _ ≤ _ := Finset.sum_le_sum fun k _ => hGe1 k
    have hCardE : (Finset.univ.erase i).card + 1 = Fintype.card (BusLabel B) := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
      have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos
      omega
    have h1 := hGe1 i
    omega
  -- Choose a unit vector `v i ∈ V i` for each `i`:
  have hUnitVec : ∀ i : BusLabel B, ∃ v : BusLabel B → ℂ, v ∈ V i ∧ star v ⬝ᵥ v = 1 := by
    intro i
    have hPos : 0 < Module.finrank ℂ (V i) := by rw [hFin1 i]; omega
    haveI : Nontrivial (V i) := Module.nontrivial_of_finrank_pos hPos
    obtain ⟨⟨v₀, hv₀Mem⟩, hv₀Ne⟩ := exists_ne (0 : V i)
    have hv₀VecNe : v₀ ≠ 0 := fun h => hv₀Ne (Subtype.ext h)
    have hNormPos : 0 < ∑ r : BusLabel B, Complex.normSq (v₀ r) := by
      obtain ⟨r₀, hr₀⟩ : ∃ r₀, v₀ r₀ ≠ 0 := by
        by_contra h; push_neg at h; exact hv₀VecNe (funext h)
      exact Finset.sum_pos' (fun r _ => Complex.normSq_nonneg _)
        ⟨r₀, Finset.mem_univ r₀, Complex.normSq_pos.mpr hr₀⟩
    let nrm : ℝ := Real.sqrt (∑ r : BusLabel B, Complex.normSq (v₀ r))
    have hnrmPos : 0 < nrm := Real.sqrt_pos.mpr hNormPos
    refine ⟨((nrm⁻¹ : ℝ) : ℂ) • v₀, Submodule.smul_mem _ _ hv₀Mem, ?_⟩
    have hSumEq : star v₀ ⬝ᵥ v₀ = ((∑ r : BusLabel B, Complex.normSq (v₀ r) : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ => by rw [mul_comm, Complex.star_def, Complex.mul_conj]
    have hSq : nrm ^ 2 = ∑ r : BusLabel B, Complex.normSq (v₀ r) := Real.sq_sqrt hNormPos.le
    calc star (((nrm⁻¹ : ℝ) : ℂ) • v₀) ⬝ᵥ (((nrm⁻¹ : ℝ) : ℂ) • v₀)
        = ((nrm⁻¹ : ℝ) : ℂ) * ((nrm⁻¹ : ℝ) : ℂ) * (star v₀ ⬝ᵥ v₀) := by
            simp only [star_smul, smul_dotProduct, dotProduct_smul, Complex.star_def,
              Complex.conj_ofReal, smul_eq_mul]; ring
      _ = ((nrm⁻¹ * nrm⁻¹ * nrm ^ 2 : ℝ) : ℂ) := by rw [hSumEq, ← hSq]; push_cast; ring
      _ = 1 := by
            have hn : nrm ≠ 0 := hnrmPos.ne'
            rw [show nrm⁻¹ * nrm⁻¹ * nrm ^ 2 = 1 by field_simp [hn], Complex.ofReal_one]
  choose v hvMem hvUnit using hUnitVec
  let W : BusMat B := fun r i => v i r
  let U : BusLabel B → QMat := fun i p q => star (v i) ⬝ᵥ (fun r => g (p, r) (q, i))
  have hFact : ∀ p q : Qubit, ∀ r i : BusLabel B, g (p, r) (q, i) = W r i * U i p q := by
    intro p q r i
    have hvSubNe : (⟨v i, hvMem i⟩ : V i) ≠ 0 := by
      intro h0
      have h1 : v i = 0 := congrArg Subtype.val h0
      have hU := hvUnit i
      rw [h1, star_zero, zero_dotProduct] at hU
      exact zero_ne_one hU
    have hTop : Submodule.span ℂ ({⟨v i, hvMem i⟩} : Set (V i)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton hvSubNe, hFin1 i]
    have hMem : (⟨fun r => g (p, r) (q, i), Submodule.subset_span ⟨p, q, rfl⟩⟩ : V i) ∈
        Submodule.span ℂ ({⟨v i, hvMem i⟩} : Set (V i)) := by rw [hTop]; trivial
    rw [Submodule.mem_span_singleton] at hMem
    obtain ⟨c, hc⟩ := hMem
    have hVecEq : (fun r => g (p, r) (q, i)) = c • v i := (congrArg Subtype.val hc).symm
    have hcEq : U i p q = c := by
      simp only [U, hVecEq, dotProduct_smul, hvUnit i, smul_eq_mul, mul_one]
    rw [hcEq]
    simpa [W, Pi.smul_apply, smul_eq_mul, mul_comm] using congrFun hVecEq r
  have hWUnit : Wᴴ * W = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, W]
    by_cases hij : i = j
    · subst hij; simpa [dotProduct, Pi.star_apply] using hvUnit i
    · simp only [hij, ↓reduceIte]
      exact hOrthV i (Finset.mem_univ i) j (Finset.mem_univ j) hij (v i) (hvMem i) (v j) (hvMem j)
  have hUUnit : ∀ i : BusLabel B, (U i)ᴴ * U i = 1 := by
    intro i; ext q₁ q₂
    have hE := congrFun (congrFun hUnit (q₁, i)) (q₂, i)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at hE ⊢
    simp_rw [hFact, star_mul'] at hE
    have hPull : (∑ p : Qubit, ∑ r : BusLabel B, star (W r i) * star (U i p q₁) * (W r i * U i p q₂)) =
        (star (v i) ⬝ᵥ v i) * ∑ p : Qubit, star (U i p q₁) * U i p q₂ := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [dotProduct, Pi.star_apply, W, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hPull, hvUnit i, one_mul] at hE
    simpa only [Prod.mk.injEq, and_true] using hE
  exact ⟨W, U, hWUnit, mul_eq_one_comm.mp hWUnit, fun i => ⟨hUUnit i, mul_eq_one_comm.mp (hUUnit i)⟩, hFact⟩

/-! ### Helper `2×2` Matrix Lemmas for Theorem A, Case 2 (`C ≠ 0`) -/

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qmat_add_smul_basis (E : QMat) :
    E = E 0 0 • Matrix.single 0 0 (1 : ℂ) + E 0 1 • Matrix.single 0 1 (1 : ℂ) +
        E 1 0 • Matrix.single 1 0 (1 : ℂ) + E 1 1 • Matrix.single 1 1 (1 : ℂ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma qmat_eq_of_mulVec_on_basis {u₀ u₁ : Qubit → ℂ}
    (h0 : star u₀ ⬝ᵥ u₀ = 1) (h1 : star u₁ ⬝ᵥ u₁ = 1) (h01 : star u₀ ⬝ᵥ u₁ = 0)
    {M N : QMat} (hM0 : M *ᵥ u₀ = N *ᵥ u₀) (hM1 : M *ᵥ u₁ = N *ᵥ u₁) : M = N := by
  let U : QMat := Matrix.of fun a b => if a = 0 then star (u₀ b) else star (u₁ b)
  have hUUh : U * Uᴴ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, star_star]
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using h0
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using h01
    · have h10 : star u₁ ⬝ᵥ u₀ = 0 := by
        have hs := congrArg star h01
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs ⊢
        simpa [mul_comm] using hs
      simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using h10
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using h1
  have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUh
  have hMU : M * Uᴴ = N * Uᴴ := by
    ext p q
    fin_cases q
    · have := congrFun hM0 p
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U] using this
    · have := congrFun hM1 p
      simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, U] using this
  calc M = (M * Uᴴ) * U := by rw [Matrix.mul_assoc, hUhU, Matrix.mul_one]
    _ = (N * Uᴴ) * U := by rw [hMU]
    _ = N := by rw [Matrix.mul_assoc, hUhU, Matrix.mul_one]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Every unital `*`-endomorphism of `M₂(ℂ)` is inner: `φ E = Uᴴ * E * U` for unitary `U`. -/
lemma qmat_unital_star_hom_inner (φ : QMat → QMat)
    (hAdd : ∀ E F, φ (E + F) = φ E + φ F)
    (hSmul : ∀ (c : ℂ) (E : QMat), φ (c • E) = c • φ E)
    (hOne : φ 1 = 1)
    (hMul : ∀ E F, φ (E * F) = φ E * φ F)
    (hStar : ∀ E, φ Eᴴ = (φ E)ᴴ) :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ E : QMat, φ E = Uᴴ * E * U := by
  let E00 : QMat := Matrix.single 0 0 1
  let E01 : QMat := Matrix.single 0 1 1
  let E10 : QMat := Matrix.single 1 0 1
  let E11 : QMat := Matrix.single 1 1 1
  have hE00_h : E00ᴴ = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
  have hE01_h : E01ᴴ = E10 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10]
  have hE10_h : E10ᴴ = E01 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10]
  have hE00_sq : E00 * E00 = E00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply, Matrix.single_apply]
  have hE01_10 : E01 * E10 = E00 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, Matrix.mul_apply, Matrix.single_apply]
  have hE10_01 : E10 * E01 = E11 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E01, E10, Matrix.mul_apply, Matrix.single_apply]
  have hE00_10 : E00 * E10 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E10, Matrix.mul_apply, Matrix.single_apply]
  have hE00_01 : E00 * E01 = E01 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply, Matrix.single_apply]
  have hE10_00 : E10 * E00 = E10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E10, Matrix.mul_apply, Matrix.single_apply]
  have hE01_00 : E01 * E00 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply, Matrix.single_apply]
  have hE10_10 : E10 * E10 = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E10, Matrix.mul_apply, Matrix.single_apply]
  have hE11_10 : E11 * E10 = E10 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E10, Matrix.mul_apply, Matrix.single_apply]
  have hSum1 : E00 + E11 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11]
  let P : QMat := φ E00
  have hPh : P.IsHermitian := by
    change (φ E00)ᴴ = φ E00; rw [← hStar, hE00_h]
  have hPsq : P * P = P := by rw [← hMul, hE00_sq]
  have hPne0 : P ≠ 0 := by
    intro hP0
    have hP0' : φ E00 = 0 := hP0
    have h01_0 : φ E01 = 0 := by
      apply eq_zero_of_trace_mul_conjTranspose_eq_zero
      rw [← hStar, hE01_h, ← hMul, hE01_10, hP0', Matrix.trace_zero]
    have h11_0 : φ E11 = 0 := by rw [← hE10_01, hMul, h01_0, Matrix.mul_zero]
    have h10 : (1 : QMat) = 0 := by rw [← hOne, ← hSum1, hAdd, hP0', h11_0, add_zero]
    exact one_ne_zero h10
  have hPne1 : P ≠ 1 := by
    intro hP1
    have hP1' : φ E00 = 1 := hP1
    have h11_0 : φ E11 = 0 := by
      have h1 := congrArg φ hSum1
      rw [hAdd, hOne, hP1'] at h1
      simpa using eq_sub_of_add_eq' h1
    have h10_0 : φ E10 = 0 := by
      apply eq_zero_of_trace_mul_conjTranspose_eq_zero
      rw [← hStar, hE10_h, ← hMul, hE10_01, h11_0, Matrix.trace_zero]
    have h00_0 : P = 0 := by
      change φ E00 = 0
      rw [← hE01_10, hMul, h10_0, Matrix.mul_zero]
    exact hPne0 h00_0
  -- Spectral theorem on `P` gives eigenvalue `1` eigenvector `u₀`:
  let V : QMat := hPh.eigenvectorUnitary
  have hVU : Vᴴ * V = 1 := Unitary.coe_star_mul_self hPh.eigenvectorUnitary
  let ev := hPh.eigenvalues
  have hSpec : P = V * Matrix.diagonal (fun k => ((ev k : ℝ) : ℂ)) * Vᴴ := hPh.spectral_theorem
  have hEv01 : ∀ k : Qubit, ev k = 0 ∨ ev k = 1 := by
    intro k
    have hDiagEq : Vᴴ * P * V = Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := by
      rw [hSpec]
      calc Vᴴ * (V * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) * Vᴴ) * V
          = (Vᴴ * V) * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := by rw [hVU, Matrix.one_mul, Matrix.mul_one]
    have hDiagSq : Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) *
        Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) =
        Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := by
      calc Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ))
          = (Vᴴ * P * V) * (Vᴴ * P * V) := by rw [hDiagEq]
        _ = Vᴴ * P * (V * Vᴴ) * P * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (P * P) * V := by
              rw [mul_eq_one_comm.mp hVU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * P * V := by rw [hPsq]
        _ = Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := hDiagEq
    have hk := congrFun (congrFun hDiagSq k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq] at hk
    have hkR : ev k * ev k = ev k := by exact_mod_cast hk
    have : ev k * (ev k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hEx1 : ∃ k : Qubit, ev k = 1 := by
    by_contra hall; push_neg at hall
    have hAll0 : ∀ k : Qubit, ev k = 0 := fun k => (hEv01 k).resolve_right (hall k)
    apply hPne0; rw [hSpec]
    have hD0 : Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) = 0 := by
      ext i j; by_cases hij : i = j <;> simp [hij, hAll0]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  obtain ⟨k₀, hk₀⟩ := hEx1
  let u₀ : Qubit → ℂ := fun p => V p k₀
  have hu₀Unit : star u₀ ⬝ᵥ u₀ = 1 := by
    simpa [u₀, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
      congrFun (congrFun hVU k₀) k₀
  have hPu₀ : P *ᵥ u₀ = u₀ := by
    funext p
    have hEq := congrFun (congrFun (by
      calc P * V = V * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) * (Vᴴ * V) := by
            rw [hSpec, Matrix.mul_assoc]
        _ = V * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ)) := by rw [hVU, Matrix.mul_one]
      : P * V = V * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ))) p) k₀
    have hR : (V * Matrix.diagonal (fun j => ((ev j : ℝ) : ℂ))) p k₀ = V p k₀ := by
      rw [Matrix.mul_diagonal]; simp [hk₀]
    rw [hR] at hEq
    simpa [u₀, Matrix.mulVec, dotProduct, Matrix.mul_apply] using hEq
  let u₁ : Qubit → ℂ := φ E10 *ᵥ u₀
  have hu₁Unit : star u₁ ⬝ᵥ u₁ = 1 := by
    calc star u₁ ⬝ᵥ u₁
        = star u₀ ⬝ᵥ ((φ E10)ᴴ * φ E10) *ᵥ u₀ := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      _ = star u₀ ⬝ᵥ P *ᵥ u₀ := by rw [← hStar, hE10_h, ← hMul, hE01_10]
      _ = 1 := by rw [hPu₀, hu₀Unit]
  have hu₀₁ : star u₀ ⬝ᵥ u₁ = 0 := by
    calc star u₀ ⬝ᵥ u₁
        = star (P *ᵥ u₀) ⬝ᵥ (φ E10 *ᵥ u₀) := by rw [hPu₀]
      _ = star u₀ ⬝ᵥ (Pᴴ * φ E10) *ᵥ u₀ := by
            rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
              ← Matrix.dotProduct_mulVec, ← Matrix.mulVec_mulVec]
      _ = star u₀ ⬝ᵥ (φ E00 * φ E10) *ᵥ u₀ := by rw [hPh.eq]
      _ = 0 := by
            rw [← hMul, hE00_10]
            have hφ0 : φ 0 = 0 := by simpa using hSmul 0 0
            rw [hφ0, Matrix.zero_mulVec, dotProduct_zero]
  let U : QMat := Matrix.of fun a b => if a = 0 then star (u₀ b) else star (u₁ b)
  have hUUh : U * Uᴴ = 1 := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply,
        ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq, star_star]
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using hu₀Unit
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using hu₀₁
    · have h10 : star u₁ ⬝ᵥ u₀ = 0 := by
        have hs := congrArg star hu₀₁
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs ⊢
        simpa [mul_comm] using hs
      simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using h10
    · simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using hu₁Unit
  have hUhU : Uᴴ * U = 1 := mul_eq_one_comm.mp hUUh
  have hU_u₀ : U *ᵥ u₀ = fun a => if a = 0 then 1 else 0 := by
    funext a; fin_cases a
    · simpa [Matrix.mulVec, dotProduct, U, Pi.star_apply] using hu₀Unit
    · have h10 : star u₁ ⬝ᵥ u₀ = 0 := by
        have hs := congrArg star hu₀₁
        simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star, star_zero] at hs ⊢
        simpa [mul_comm] using hs
      simpa [Matrix.mulVec, dotProduct, U, Pi.star_apply] using h10
  have hU_u₁ : U *ᵥ u₁ = fun a => if a = 1 then 1 else 0 := by
    funext a; fin_cases a
    · simpa [Matrix.mulVec, dotProduct, U, Pi.star_apply] using hu₀₁
    · simpa [Matrix.mulVec, dotProduct, U, Pi.star_apply] using hu₁Unit
  have hUh_e₀ : Uᴴ *ᵥ (fun a : Qubit => if a = 0 then 1 else 0) = u₀ := by
    rw [← hU_u₀, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
  have hUh_e₁ : Uᴴ *ᵥ (fun a : Qubit => if a = 1 then 1 else 0) = u₁ := by
    rw [← hU_u₁, Matrix.mulVec_mulVec, hUhU, Matrix.one_mulVec]
  have hφ0 : φ 0 = 0 := by simpa using hSmul 0 0
  have hBasis (a b : Qubit) : φ (Matrix.single a b (1 : ℂ)) = Uᴴ * Matrix.single a b (1 : ℂ) * U := by
    apply qmat_eq_of_mulVec_on_basis hu₀Unit hu₁Unit hu₀₁
    · -- on u₀:
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_u₀]
      fin_cases a <;> fin_cases b
      · have h1 : E00 *ᵥ (fun x : Qubit => if x = 0 then 1 else 0) = fun x => if x = 0 then 1 else 0 := by
          funext x; fin_cases x <;> simp [E00, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change P *ᵥ u₀ = Uᴴ *ᵥ (E00 *ᵥ (fun x => if x = 0 then 1 else 0))
        rw [h1, hUh_e₀, hPu₀]
      · have h1 : E01 *ᵥ (fun x : Qubit => if x = 0 then 1 else 0) = 0 := by
          funext x; fin_cases x <;> simp [E01, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change φ E01 *ᵥ u₀ = Uᴴ *ᵥ (E01 *ᵥ (fun x => if x = 0 then 1 else 0))
        rw [h1, Matrix.mulVec_zero, ← hPu₀, Matrix.mulVec_mulVec, ← hMul, hE01_00, hφ0, Matrix.zero_mulVec]
      · have h1 : E10 *ᵥ (fun x : Qubit => if x = 0 then 1 else 0) = fun x => if x = 1 then 1 else 0 := by
          funext x; fin_cases x <;> simp [E10, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change u₁ = Uᴴ *ᵥ (E10 *ᵥ (fun x => if x = 0 then 1 else 0))
        rw [h1, hUh_e₁]
      · have h1 : E11 *ᵥ (fun x : Qubit => if x = 0 then 1 else 0) = 0 := by
          funext x; fin_cases x <;> simp [E11, Matrix.mulVec, dotProduct, Matrix.single_apply]
        have hE11_00 : E11 * E00 = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11, Matrix.mul_apply, Matrix.single_apply]
        change φ E11 *ᵥ u₀ = Uᴴ *ᵥ (E11 *ᵥ (fun x => if x = 0 then 1 else 0))
        rw [h1, Matrix.mulVec_zero, ← hPu₀, Matrix.mulVec_mulVec, ← hMul, hE11_00, hφ0, Matrix.zero_mulVec]
    · -- on u₁:
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hU_u₁]
      fin_cases a <;> fin_cases b
      · have h1 : E00 *ᵥ (fun x : Qubit => if x = 1 then 1 else 0) = 0 := by
          funext x; fin_cases x <;> simp [E00, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change φ E00 *ᵥ (φ E10 *ᵥ u₀) = Uᴴ *ᵥ (E00 *ᵥ (fun x => if x = 1 then 1 else 0))
        rw [h1, Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hMul, hE00_10, hφ0, Matrix.zero_mulVec]
      · have h1 : E01 *ᵥ (fun x : Qubit => if x = 1 then 1 else 0) = fun x => if x = 0 then 1 else 0 := by
          funext x; fin_cases x <;> simp [E01, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change φ E01 *ᵥ (φ E10 *ᵥ u₀) = Uᴴ *ᵥ (E01 *ᵥ (fun x => if x = 1 then 1 else 0))
        rw [h1, hUh_e₀, Matrix.mulVec_mulVec, ← hMul, hE01_10, hPu₀]
      · have h1 : E10 *ᵥ (fun x : Qubit => if x = 1 then 1 else 0) = 0 := by
          funext x; fin_cases x <;> simp [E10, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change φ E10 *ᵥ (φ E10 *ᵥ u₀) = Uᴴ *ᵥ (E10 *ᵥ (fun x => if x = 1 then 1 else 0))
        rw [h1, Matrix.mulVec_zero, Matrix.mulVec_mulVec, ← hMul, hE10_10, hφ0, Matrix.zero_mulVec]
      · have h1 : E11 *ᵥ (fun x : Qubit => if x = 1 then 1 else 0) = fun x => if x = 1 then 1 else 0 := by
          funext x; fin_cases x <;> simp [E11, Matrix.mulVec, dotProduct, Matrix.single_apply]
        change φ E11 *ᵥ (φ E10 *ᵥ u₀) = Uᴴ *ᵥ (E11 *ᵥ (fun x => if x = 1 then 1 else 0))
        rw [h1, hUh_e₁, Matrix.mulVec_mulVec, ← hMul, hE11_10]
  refine ⟨U, hUhU, hUUh, fun E => ?_⟩
  conv_lhs => rw [qmat_add_smul_basis E]
  conv_rhs => rw [qmat_add_smul_basis E]
  simp only [hAdd, hSmul, hBasis, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Any two `ℂ`-linearly independent `2×2` Hermitian matrices have `A`, `B`, or `A + B` invertible. -/
lemma qmat_exists_det_ne_zero_of_two_herm {A B : QMat}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hLI : ∀ c₁ c₂ : ℂ, c₁ • A + c₂ • B = 0 → c₁ = 0 ∧ c₂ = 0) :
    A.det ≠ 0 ∨ B.det ≠ 0 ∨ (A + B).det ≠ 0 := by
  by_contra hAll; push_neg at hAll
  obtain ⟨hdA, hdB, hdAB⟩ := hAll
  have hAne : A ≠ 0 := fun h => by
    have := (hLI 1 0 (by simp [h])).1; exact one_ne_zero this
  have hBne : B ≠ 0 := fun h => by
    have := (hLI 0 1 (by simp [h])).2; exact one_ne_zero this
  -- Spectral rank-1 decomposition of singular nonzero `2×2` Hermitian `A` and `B`:
  have hRank1 : ∀ M : QMat, M.IsHermitian → M ≠ 0 → M.det = 0 →
      ∃ (s : ℝ) (u : Qubit → ℂ), s ≠ 0 ∧ star u ⬝ᵥ u = 1 ∧ M = ((s : ℝ) : ℂ) • Matrix.vecMulVec u (star u) := by
    intro M hM hMne hdM
    let V : QMat := hM.eigenvectorUnitary
    have hVU : Vᴴ * V = 1 := Unitary.coe_star_mul_self hM.eigenvectorUnitary
    have hSpec : M = V * Matrix.diagonal (fun k => ((hM.eigenvalues k : ℝ) : ℂ)) * Vᴴ := hM.spectral_theorem
    have hDetV : V.det * Vᴴ.det = 1 := by rw [← Matrix.det_mul, mul_eq_one_comm.mp hVU, Matrix.det_one]
    have hDetEv : ((hM.eigenvalues 0 : ℝ) : ℂ) * ((hM.eigenvalues 1 : ℝ) : ℂ) = 0 := by
      have h1 := congrArg Matrix.det hSpec
      rw [hdM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two] at h1
      have hVne : V.det * Vᴴ.det ≠ 0 := by rw [hDetV]; exact one_ne_zero
      have h2 : (V.det * Vᴴ.det) * (((hM.eigenvalues 0 : ℝ) : ℂ) * ((hM.eigenvalues 1 : ℝ) : ℂ)) = 0 := by
        linear_combination -h1
      exact (mul_eq_zero.mp h2).resolve_left hVne
    have hEvZero : hM.eigenvalues 0 = 0 ∨ hM.eigenvalues 1 = 0 := by
      rcases mul_eq_zero.mp hDetEv with h0 | h1
      · exact Or.inl (by exact_mod_cast h0)
      · exact Or.inr (by exact_mod_cast h1)
    have hPick : ∃ k : Qubit, hM.eigenvalues k ≠ 0 ∧ ∀ j : Qubit, j ≠ k → hM.eigenvalues j = 0 := by
      rcases hEvZero with h0 | h1
      · refine ⟨1, ?_, fun j hj => by fin_cases j <;> first | exact h0 | exact (hj rfl).elim⟩
        intro h1; apply hMne; rw [hSpec]
        have hD : Matrix.diagonal (fun k => ((hM.eigenvalues k : ℝ) : ℂ)) = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
        rw [hD, Matrix.mul_zero, Matrix.zero_mul]
      · refine ⟨0, ?_, fun j hj => by fin_cases j <;> first | exact h1 | exact (hj rfl).elim⟩
        intro h0; apply hMne; rw [hSpec]
        have hD : Matrix.diagonal (fun k => ((hM.eigenvalues k : ℝ) : ℂ)) = 0 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [h0, h1]
        rw [hD, Matrix.mul_zero, Matrix.zero_mul]
    obtain ⟨k, hkNe, hkOther⟩ := hPick
    refine ⟨hM.eigenvalues k, fun p => V p k, hkNe, ?_, ?_⟩
    · simpa [dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun hVU k) k
    · ext p q
      have hE := congrFun (congrFun hSpec p) q
      rw [hE]
      simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
      rw [Finset.sum_eq_single k]
      · rw [Finset.sum_eq_single k]
        · simp; ring
        · intro j _ hjk; simp [hjk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      · intro j _ hjk
        have hj0 : hM.eigenvalues j = 0 := hkOther j hjk
        have hInner : (∑ x : Qubit, V p x * if x = j then ((hM.eigenvalues x : ℝ) : ℂ) else 0) = 0 := by
          rw [Finset.sum_eq_single j]
          · simp [hj0]
          · intro x _ hxj; simp [hxj]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        rw [hInner, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
  obtain ⟨sa, u, hsa, hu, rfl⟩ := hRank1 A hA hAne hdA
  obtain ⟨sb, v, hsb, hv, rfl⟩ := hRank1 B hB hBne hdB
  -- Compute `(sa |u><u| + sb |v><v|).det = sa * sb * normSq(u 0 * v 1 - u 1 * v 0)`:
  have hDetSum : (((sa : ℝ) : ℂ) • Matrix.vecMulVec u (star u) +
      ((sb : ℝ) : ℂ) • Matrix.vecMulVec v (star v)).det =
      ((sa : ℝ) : ℂ) * ((sb : ℝ) : ℂ) * ((Complex.normSq (u 0 * v 1 - u 1 * v 0) : ℝ) : ℂ) := by
    rw [Matrix.det_fin_two]
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.star_apply, smul_eq_mul]
    rw [← Complex.mul_conj, ← Complex.star_def, star_sub, star_mul', star_mul']
    ring
  rw [hDetSum] at hdAB
  have hSab : ((sa : ℝ) : ℂ) * ((sb : ℝ) : ℂ) ≠ 0 := by
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hsa) (Complex.ofReal_ne_zero.mpr hsb)
  have hCross0 : u 0 * v 1 - u 1 * v 0 = 0 := by
    have hN : ((Complex.normSq (u 0 * v 1 - u 1 * v 0) : ℝ) : ℂ) = 0 :=
      (mul_eq_zero.mp hdAB).resolve_left hSab
    exact Complex.normSq_eq_zero.mp (by exact_mod_cast hN)
  -- Hence `v` is a scalar multiple of `u`, so `|v><v| = |u><u|`!
  have hProjEq : Matrix.vecMulVec v (star v) = Matrix.vecMulVec u (star u) := by
    let α : ℂ := star u ⬝ᵥ v
    have hvEq : v = α • u := by
      funext p
      have hC : u 0 * v 1 = u 1 * v 0 := sub_eq_zero.mp hCross0
      simp only [α, dotProduct, Pi.star_apply, Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul]
      have hu' : star (u 0) * u 0 + star (u 1) * u 1 = 1 := by
        simpa [dotProduct, Pi.star_apply, Fin.sum_univ_two] using hu
      fin_cases p
      · calc v 0 = (star (u 0) * u 0 + star (u 1) * u 1) * v 0 := by rw [hu', one_mul]
          _ = star (u 0) * v 0 * u 0 + star (u 1) * (u 1 * v 0) := by ring
          _ = star (u 0) * v 0 * u 0 + star (u 1) * (u 0 * v 1) := by rw [← hC]
          _ = (star (u 0) * v 0 + star (u 1) * v 1) * u 0 := by ring
      · calc v 1 = (star (u 0) * u 0 + star (u 1) * u 1) * v 1 := by rw [hu', one_mul]
          _ = star (u 0) * (u 0 * v 1) + star (u 1) * v 1 * u 1 := by ring
          _ = star (u 0) * (u 1 * v 0) + star (u 1) * v 1 * u 1 := by rw [hC]
          _ = (star (u 0) * v 0 + star (u 1) * v 1) * u 1 := by ring
    have hα1 : star α * α = 1 := by
      have h1 := hv
      rw [hvEq, star_smul, smul_dotProduct, dotProduct_smul, hu, smul_eq_mul, smul_eq_mul, mul_one] at h1
      exact h1
    ext p q
    simp only [Matrix.vecMulVec_apply, Pi.star_apply, hvEq, Pi.smul_apply, smul_eq_mul, star_mul']
    calc α * u p * (star α * star (u q)) = (star α * α) * (u p * star (u q)) := by ring
      _ = u p * star (u q) := by rw [hα1, one_mul]
  have hDep := hLI ((sb : ℝ) : ℂ) (-((sa : ℝ) : ℂ)) (by
    rw [hProjEq]; ext i j; simp; ring)
  exact hsb (by exact_mod_cast hDep.1)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- The commutant of any non-scalar `2×2` matrix `R` lies inside `span ℂ {1, R}`. -/
lemma qmat_commutant_le_span_one_self {R M : QMat} (hNS : ¬ ∃ c : ℂ, R = c • (1 : QMat))
    (hComm : R * M = M * R) : M ∈ Submodule.span ℂ ({(1 : QMat), R} : Set QMat) := by
  have hE00 := congrFun (congrFun hComm 0) 0
  have hE01 := congrFun (congrFun hComm 0) 1
  have hE10 := congrFun (congrFun hComm 1) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_two] at hE00 hE01 hE10
  by_cases h01 : R 0 1 ≠ 0
  · let b : ℂ := M 0 1 / R 0 1
    let a : ℂ := M 0 0 - b * R 0 0
    have hEq : M = a • (1 : QMat) + b • R := by
      have hM01 : M 0 1 = b * R 0 1 := by simp [b, div_mul_cancel₀ _ h01]
      have hM00 : M 0 0 = a + b * R 0 0 := by simp [a]
      have hM10 : M 1 0 = b * R 1 0 := by
        have h1 : R 0 1 * M 1 0 = M 0 1 * R 1 0 := by linear_combination hE00
        rw [hM01] at h1
        exact mul_left_cancel₀ h01 (by linear_combination h1)
      have hM11 : M 1 1 = a + b * R 1 1 := by
        have h1 : R 0 1 * (M 1 1 - M 0 0) = M 0 1 * (R 1 1 - R 0 0) := by linear_combination hE01
        rw [hM01] at h1
        have h2 : M 1 1 - M 0 0 = b * (R 1 1 - R 0 0) := mul_left_cancel₀ h01 (by linear_combination h1)
        linear_combination h2 + hM00
      ext i j; fin_cases i <;> fin_cases j <;> simp [hM00, hM01, hM10, hM11]
    rw [hEq]
    exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  · push_neg at h01
    by_cases h10 : R 1 0 ≠ 0
    · let b : ℂ := M 1 0 / R 1 0
      let a : ℂ := M 0 0 - b * R 0 0
      have hEq : M = a • (1 : QMat) + b • R := by
        have hM10 : M 1 0 = b * R 1 0 := by simp [b, div_mul_cancel₀ _ h10]
        have hM00 : M 0 0 = a + b * R 0 0 := by simp [a]
        have hM01 : M 0 1 = 0 := by
          have h1 : M 0 1 * R 1 0 = 0 := by linear_combination -hE00 + h01 * M 1 0
          exact (mul_eq_zero.mp h1).resolve_right h10
        have hM11 : M 1 1 = a + b * R 1 1 := by
          have h1 : R 1 0 * (M 0 0 - M 1 1) = M 1 0 * (R 0 0 - R 1 1) := by linear_combination hE10
          rw [hM10] at h1
          have h2 : M 0 0 - M 1 1 = b * (R 0 0 - R 1 1) := mul_left_cancel₀ h10 (by linear_combination h1)
          linear_combination -h2 + hM00
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, hM00, hM01, hM10, hM11]
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    · push_neg at h10
      have hDiff : R 0 0 - R 1 1 ≠ 0 := by
        intro hEq0
        apply hNS; refine ⟨R 0 0, ?_⟩
        have hD : R 1 1 = R 0 0 := by linear_combination -hEq0
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hD]
      have hM01 : M 0 1 = 0 := by
        have h1 : (R 0 0 - R 1 1) * M 0 1 = 0 := by linear_combination hE01 - h01 * M 1 1 + h01 * M 0 0
        exact (mul_eq_zero.mp h1).resolve_left hDiff
      have hM10 : M 1 0 = 0 := by
        have h1 : (R 0 0 - R 1 1) * M 1 0 = 0 := by linear_combination -hE10 + h10 * M 0 0 - h10 * M 1 1
        exact (mul_eq_zero.mp h1).resolve_left hDiff
      let b : ℂ := (M 0 0 - M 1 1) / (R 0 0 - R 1 1)
      let a : ℂ := M 0 0 - b * R 0 0
      have hEq : M = a • (1 : QMat) + b • R := by
        have hM11 : M 1 1 = a + b * R 1 1 := by
          simp only [a, b]; field_simp [hDiff]; ring
        ext i j; fin_cases i <;> fin_cases j <;> simp [h01, h10, hM01, hM10, a, hM11]
      rw [hEq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert _ _)))
        (Submodule.smul_mem _ b (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- If a `2×2` matrix `R` commutes with 3 `ℂ`-linearly independent matrices, `R` is scalar. -/
lemma qmat_scalar_of_commute_three {R M₁ M₂ M₃ : QMat}
    (hLI : LinearIndependent ℂ ![M₁, M₂, M₃])
    (h1 : R * M₁ = M₁ * R) (h2 : R * M₂ = M₂ * R) (h3 : R * M₃ = M₃ * R) :
    ∃ c : ℂ, R = c • (1 : QMat) := by
  by_contra hNS
  let S : Submodule ℂ QMat := Submodule.span ℂ ({(1 : QMat), R} : Set QMat)
  have hMem : ∀ k : Fin 3, ![M₁, M₂, M₃] k ∈ S := fun k => by
    fin_cases k
    · exact qmat_commutant_le_span_one_self hNS h1
    · exact qmat_commutant_le_span_one_self hNS h2
    · exact qmat_commutant_le_span_one_self hNS h3
  have hLe3 : 3 ≤ Module.finrank ℂ S := by
    let f : Fin 3 → S := fun k => ⟨![M₁, M₂, M₃] k, hMem k⟩
    have hfLI : LinearIndependent ℂ f := by
      rw [Fintype.linearIndependent_iff] at hLI ⊢
      intro g hg
      exact hLI g (by
        have := congrArg Subtype.val hg
        simpa [f] using this)
    simpa using hfLI.fintype_card_le_finrank
  have hLe2 : Module.finrank ℂ S ≤ 2 := by
    let F : Finset QMat := {(1 : QMat), R}
    have hEqS : S = Submodule.span ℂ (F : Set QMat) := by simp [S, F]
    rw [hEqS]
    exact (finrank_span_le_card (F : Set QMat)).trans (by
      simpa using (Finset.card_le_two : F.card ≤ 2))
  omega

/-! ### Linearity, `*`-Preservation, Non-Scalar Kernel, and Case 2 Normal Form -/

omit [Nonempty B] in
lemma alphaDiag_add (g : SiteGate B) (i : BusLabel B) (E F : QMat) :
    alphaDiag g i (E + F) = alphaDiag g i E + alphaDiag g i F := by
  ext p q
  have hK : (E + F) ⊗ₖ (1 : BusMat B) = E ⊗ₖ (1 : BusMat B) + F ⊗ₖ (1 : BusMat B) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, add_mul]
  simp only [alphaDiag, hK, Matrix.mul_add, Matrix.add_mul, Matrix.add_apply]

omit [Nonempty B] in
lemma alphaDiag_smul (g : SiteGate B) (i : BusLabel B) (c : ℂ) (E : QMat) :
    alphaDiag g i (c • E) = c • alphaDiag g i E := by
  ext p q
  have hK : (c • E) ⊗ₖ (1 : BusMat B) = c • (E ⊗ₖ (1 : BusMat B)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
  simp only [alphaDiag, hK, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply]

omit [Nonempty B] in
lemma alphaDiag_one (g : SiteGate B) (hg : gᴴ * g = 1) (i : BusLabel B) :
    alphaDiag g i 1 = 1 := by
  ext p q
  have hK : (1 : QMat) ⊗ₖ (1 : BusMat B) = 1 := Matrix.one_kronecker_one
  simp only [alphaDiag, hK, Matrix.mul_one, hg, Matrix.one_apply, Prod.mk.injEq, and_true]

omit [Nonempty B] in
lemma alphaDiag_conjTranspose (g : SiteGate B) (i : BusLabel B) (E : QMat) :
    alphaDiag g i Eᴴ = (alphaDiag g i E)ᴴ := by
  ext p q
  have hK : Eᴴ ⊗ₖ (1 : BusMat B) = (E ⊗ₖ (1 : BusMat B))ᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases hb : b₁ = b₂ <;> simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hb, eq_comm]
  have hAdj : gᴴ * (E ⊗ₖ (1 : BusMat B))ᴴ * g = (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  simp [alphaDiag, hK, hAdj, Matrix.conjTranspose_apply]

omit [Nonempty B] in
lemma alphaOff_add (H : BusMat B) (g : SiteGate B) (E F : QMat) :
    alphaOff H g (E + F) = alphaOff H g E + alphaOff H g F := by
  ext p q
  have hK : (E + F) ⊗ₖ (1 : BusMat B) = E ⊗ₖ (1 : BusMat B) + F ⊗ₖ (1 : BusMat B) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, add_mul]
  have hM : (show BusMat B from fun i j => (gᴴ * ((E + F) ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) =
      (show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) +
      (show BusMat B from fun i j => (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) := by
    ext i j; simp [hK, Matrix.mul_add, Matrix.add_mul]
  simp only [alphaOff, hM, Matrix.mul_add, Matrix.trace_add, add_div, Matrix.add_apply]

omit [Nonempty B] in
lemma alphaOff_smul (H : BusMat B) (g : SiteGate B) (c : ℂ) (E : QMat) :
    alphaOff H g (c • E) = c • alphaOff H g E := by
  ext p q
  have hK : (c • E) ⊗ₖ (1 : BusMat B) = c • (E ⊗ₖ (1 : BusMat B)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply, mul_assoc]
  have hM : (show BusMat B from fun i j => (gᴴ * ((c • E) ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) =
      c • (show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) := by
    ext i j; simp [hK]
  simp only [alphaOff, hM, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_div_assoc, Matrix.smul_apply]

omit [Nonempty B] in
lemma alphaOff_one (H : BusMat B) (hd : ∀ i, H i i = 0) (g : SiteGate B) (hg : gᴴ * g = 1) :
    alphaOff H g 1 = 0 := by
  ext p q
  have hK : (1 : QMat) ⊗ₖ (1 : BusMat B) = 1 := Matrix.one_kronecker_one
  have hM : (show BusMat B from fun i j => (gᴴ * ((1 : QMat) ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) =
      if p = q then (1 : BusMat B) else 0 := by
    ext i j
    rw [hK, Matrix.mul_one, hg]
    by_cases hpq : p = q <;> by_cases hij : i = j <;> simp [hpq, hij, Matrix.one_apply]
  have hTr : (H * (show BusMat B from fun i j => (gᴴ * ((1 : QMat) ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j))).trace = 0 := by
    rw [hM]
    by_cases hpq : p = q
    · simp only [hpq, ↓reduceIte, Matrix.mul_one, Matrix.trace, Matrix.diag_apply]
      exact Finset.sum_eq_zero fun i _ => hd i
    · simp [hpq]
  change (H * (show BusMat B from fun i j => (gᴴ * ((1 : QMat) ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j))).trace / (H * H).trace = 0
  rw [hTr, zero_div]

omit [Nonempty B] in
lemma alphaOff_conjTranspose (H : BusMat B) (hH : H.IsHermitian) (g : SiteGate B) (E : QMat) :
    alphaOff H g Eᴴ = (alphaOff H g E)ᴴ := by
  ext p q
  have hK : Eᴴ ⊗ₖ (1 : BusMat B) = (E ⊗ₖ (1 : BusMat B))ᴴ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    by_cases hb : b₁ = b₂ <;> simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, hb, eq_comm]
  have hAdj : gᴴ * (E ⊗ₖ (1 : BusMat B))ᴴ * g = (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g)ᴴ := by
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hM : (show BusMat B from fun i j => (gᴴ * (Eᴴ ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j)) =
      (show BusMat B from fun i j => (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (q, i) (p, j))ᴴ := by
    ext i j; simp [hK, hAdj, Matrix.conjTranspose_apply]
  have hH2Real : star (H * H).trace = (H * H).trace := by
    have h1 := trace_hermitian_mul_conjTranspose H H hH
    rw [hH.eq] at h1; exact h1.symm
  simp only [alphaOff, Matrix.conjTranspose_apply, hM, trace_hermitian_mul_conjTranspose H _ hH,
    star_div₀, hH2Real]

/-- Every nonzero `alphaOff H g` has a non-scalar Hermitian matrix in its kernel (`dim ker C ≥ 2`). -/
lemma alphaOff_exists_hermitian_nonscalar_ker (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hCne : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0) :
    ∃ M : QMat, M.IsHermitian ∧ alphaOff H g M = 0 ∧ ¬ ∃ c : ℂ, M = c • (1 : QMat) := by
  have hgU := localLiftA_unitary_pair ctx g hg
  let C := alphaOff H g
  let A := alphaDiag g
  have hC1 : C 1 = 0 := alphaOff_one H hd g hgU.1
  -- If `∃ E, C E = 0 ∧ ¬ scalar E`, take Hermitian part `E + Eᴴ` or `(-I) • (E - Eᴴ)`!
  suffices hEx : ∃ E : QMat, C E = 0 ∧ ¬ ∃ c : ℂ, E = c • (1 : QMat) by
    obtain ⟨E, hCE, hNS⟩ := hEx
    let H₁ : QMat := E + Eᴴ
    let H₂ : QMat := (-Complex.I) • (E - Eᴴ)
    have hH1 : H₁.IsHermitian := by
      change (E + Eᴴ)ᴴ = E + Eᴴ; simp [Matrix.conjTranspose_add, add_comm]
    have hH2 : H₂.IsHermitian := by
      change ((-Complex.I) • (E - Eᴴ))ᴴ = (-Complex.I) • (E - Eᴴ)
      rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_conjTranspose]
      ext i j; simp; ring
    have hCH1 : C H₁ = 0 := by
      simp [H₁, C, alphaOff_add, alphaOff_conjTranspose H hH g, hCE]
    have hCH2 : C H₂ = 0 := by
      have hSub : E - Eᴴ = E + (-1 : ℂ) • Eᴴ := by ext i j; simp [sub_eq_add_neg]
      change alphaOff H g ((-Complex.I) • (E - Eᴴ)) = 0
      rw [hSub, alphaOff_smul, alphaOff_add, alphaOff_smul, alphaOff_conjTranspose H hH g]
      simp [show alphaOff H g E = 0 from hCE]
    by_cases hs1 : ∃ c : ℂ, H₁ = c • (1 : QMat)
    · refine ⟨H₂, hH2, hCH2, ?_⟩
      rintro ⟨c₂, hc₂⟩
      obtain ⟨c₁, hc₁⟩ := hs1
      apply hNS
      refine ⟨(c₁ + Complex.I * c₂) / 2, ?_⟩
      ext i j
      have e1 := congrFun (congrFun hc₁ i) j
      have e2 := congrFun (congrFun hc₂ i) j
      simp only [H₁, H₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      have h2E : 2 * E i j = (c₁ + Complex.I * c₂) * (1 : QMat) i j := by
        calc 2 * E i j = (E i j + Eᴴ i j) + Complex.I * ((-Complex.I) * (E i j - Eᴴ i j)) := by
              linear_combination (E i j - Eᴴ i j) * hI2
          _ = c₁ * (1 : QMat) i j + Complex.I * (c₂ * (1 : QMat) i j) := by rw [e1, e2]
          _ = (c₁ + Complex.I * c₂) * (1 : QMat) i j := by ring
      linear_combination h2E / 2
    · exact ⟨H₁, hH1, hCH1, hs1⟩
  -- Now prove `∃ E, C E = 0 ∧ ¬ scalar E` by contradiction:
  by_contra hOnlyScalar
  push_neg at hOnlyScalar
  -- 1. Pauli matrices `pX, pY, pZ` are Hermitian, traceless, and their images `C pX, C pY, C pZ` are ℂ-lin. indep.:
  let pX : QMat := Matrix.of fun i j => if i ≠ j then 1 else 0
  let pY : QMat := Matrix.of fun i j => if i = 0 ∧ j = 1 then -Complex.I else if i = 1 ∧ j = 0 then Complex.I else 0
  let pZ : QMat := Matrix.of fun i j => if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0
  have hpXh : pX.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [pX]
  have hpYh : pY.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [pY]
  have hpZh : pZ.IsHermitian := by ext i j; fin_cases i <;> fin_cases j <;> simp [pZ]
  have hCLin : LinearIndependent ℂ ![C pX, C pY, C pZ] := by
    rw [Fintype.linearIndependent_iff]
    intro f hf
    let E : QMat := f 0 • pX + f 1 • pY + f 2 • pZ
    have hCE0 : C E = 0 := by
      simp only [E, C, alphaOff_add, alphaOff_smul]
      simpa [Fin.sum_univ_three] using hf
    obtain ⟨c, hc⟩ := hOnlyScalar E hCE0
    have h00 := congrFun (congrFun hc 0) 0
    have h11 := congrFun (congrFun hc 1) 1
    have h01 := congrFun (congrFun hc 0) 1
    have h10 := congrFun (congrFun hc 1) 0
    simp [E, pX, pY, pZ] at h00 h11 h01 h10
    have hf2 : f 2 = 0 := by linear_combination (h00 - h11) / 2
    have hf0 : f 0 = 0 := by linear_combination (h01 + h10) / 2
    have hf1 : f 1 = 0 := by
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      have : Complex.I * f 1 = 0 := by linear_combination (h10 - h01) / 2
      exact (mul_eq_zero.mp this).resolve_left hI
    intro k; fin_cases k <;> assumption
  -- 2. Find `F₀` with `(C F₀).det ≠ 0` using `qmat_exists_det_ne_zero_of_two_herm`:
  have hCXh : (C pX).IsHermitian := by change (C pX)ᴴ = C pX; rw [← alphaOff_conjTranspose H hH g, hpXh.eq]
  have hCZh : (C pZ).IsHermitian := by change (C pZ)ᴴ = C pZ; rw [← alphaOff_conjTranspose H hH g, hpZh.eq]
  have hLI2 : ∀ c₁ c₂ : ℂ, c₁ • C pX + c₂ • C pZ = 0 → c₁ = 0 ∧ c₂ = 0 := by
    intro c₁ c₂ h0
    have hAll := (Fintype.linearIndependent_iff.mp hCLin) ![c₁, 0, c₂] (by
      simpa [Fin.sum_univ_three] using h0)
    exact ⟨hAll 0, hAll 2⟩
  have hExInv : ∃ F₀ : QMat, (C F₀).det ≠ 0 := by
    rcases qmat_exists_det_ne_zero_of_two_herm hCXh hCZh hLI2 with h1 | h2 | h3
    · exact ⟨pX, h1⟩
    · exact ⟨pZ, h2⟩
    · exact ⟨pX + pZ, by rw [show C (pX + pZ) = C pX + C pZ from alphaOff_add H g pX pZ]; exact h3⟩
  obtain ⟨F₀, hF₀det⟩ := hExInv
  have hF₀invL : (C F₀)⁻¹ * C F₀ = 1 := Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hF₀det)
  have hF₀invR : C F₀ * (C F₀)⁻¹ = 1 := Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF₀det)
  -- 3. On EVERY active edge `(i, j)` (`H i j ≠ 0`), `A i E - A j E = γ_{ij} • C E` with real `γ_{ij}`:
  have hEdgeDiff : ∀ i j : BusLabel B, H i j ≠ 0 →
      ∃ γ : ℝ, ∀ E : QMat, A i E - A j E = ((γ : ℝ) : ℂ) • C E := by
    intro i j hHij
    have hij : i ≠ j := by rintro rfl; exact hHij (hd i)
    have hHji : H j i ≠ 0 := by
      have hS : H j i = star (H i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
      rw [hS]; exact star_ne_zero.mpr hHij
    let lam_ij : ℂ := (H * H) i j / H i j
    let lam_ji : ℂ := (H * H) j i / H j i
    let mu : ℂ := lam_ij - lam_ji
    have hEqRel : ∀ E F : QMat, (A i E - A j E + mu • C E) * C F = C E * (A i F - A j F) := by
      intro E F
      have h1 := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg i j hij E F
      have h2 := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg j i hij.symm E F
      have h1' : C (E * F) = A i E * C F + C E * A j F + lam_ij • (C E * C F) := by
        have := congrArg (fun M => (H i j)⁻¹ • M) h1
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hHij, one_smul] at this
        simpa [lam_ij, div_eq_inv_mul] using this
      have h2' : C (E * F) = A j E * C F + C E * A i F + lam_ji • (C E * C F) := by
        have := congrArg (fun M => (H j i)⁻¹ • M) h2
        simp only [smul_add, smul_smul, inv_mul_cancel₀ hHji, one_smul] at this
        simpa [lam_ji, div_eq_inv_mul] using this
      have hSub : (A i E * C F + C E * A j F + lam_ij • (C E * C F)) -
          (A j E * C F + C E * A i F + lam_ji • (C E * C F)) = 0 := by rw [← h1', ← h2', sub_self]
      ext p q
      have hSubE := congrFun (congrFun hSub p) q
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply,
        Matrix.zero_apply, smul_eq_mul, mu] at hSubE ⊢
      simp only [Fin.sum_univ_two] at hSubE ⊢
      linear_combination hSubE
    let R : QMat := (A i F₀ - A j F₀) * (C F₀)⁻¹
    let L : QMat := (C F₀)⁻¹ * (A i F₀ - A j F₀ + mu • C F₀)
    have hRight : ∀ E : QMat, A i E - A j E + mu • C E = C E * R := by
      intro E
      calc A i E - A j E + mu • C E
          = (A i E - A j E + mu • C E) * (C F₀ * (C F₀)⁻¹) := by rw [hF₀invR, Matrix.mul_one]
        _ = ((A i E - A j E + mu • C E) * C F₀) * (C F₀)⁻¹ := by rw [Matrix.mul_assoc]
        _ = (C E * (A i F₀ - A j F₀)) * (C F₀)⁻¹ := by rw [hEqRel E F₀]
        _ = C E * R := by rw [Matrix.mul_assoc]
    have hLeft : ∀ F : QMat, A i F - A j F = L * C F := by
      intro F
      calc A i F - A j F
          = ((C F₀)⁻¹ * C F₀) * (A i F - A j F) := by rw [hF₀invL, Matrix.one_mul]
        _ = (C F₀)⁻¹ * (C F₀ * (A i F - A j F)) := by rw [Matrix.mul_assoc]
        _ = (C F₀)⁻¹ * ((A i F₀ - A j F₀ + mu • C F₀) * C F) := by rw [hEqRel F₀ F]
        _ = L * C F := by rw [Matrix.mul_assoc]
    have hCommR : ∀ E : QMat, R * ((C F₀)⁻¹ * C E) = ((C F₀)⁻¹ * C E) * R := by
      have hRL : ∀ E : QMat, (L + mu • 1) * C E = C E * R := fun E => by
        calc (L + mu • 1) * C E = L * C E + mu • C E := by rw [Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul]
          _ = A i E - A j E + mu • C E := by rw [← hLeft E]
          _ = C E * R := hRight E
      have hL1 : L + mu • 1 = C F₀ * R * (C F₀)⁻¹ := by
        calc L + mu • 1 = (L + mu • 1) * (C F₀ * (C F₀)⁻¹) := by rw [hF₀invR, Matrix.mul_one]
          _ = ((L + mu • 1) * C F₀) * (C F₀)⁻¹ := by rw [Matrix.mul_assoc]
          _ = (C F₀ * R) * (C F₀)⁻¹ := by rw [hRL F₀]
      intro E
      calc R * ((C F₀)⁻¹ * C E)
          = (C F₀)⁻¹ * (C F₀ * R * (C F₀)⁻¹ * C E) := by
              simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc (C F₀)⁻¹, hF₀invL, Matrix.one_mul]
        _ = (C F₀)⁻¹ * ((L + mu • 1) * C E) := by rw [← hL1]
        _ = (C F₀)⁻¹ * (C E * R) := by rw [hRL E]
        _ = ((C F₀)⁻¹ * C E) * R := by rw [Matrix.mul_assoc]
    have hLIinv : LinearIndependent ℂ ![(C F₀)⁻¹ * C pX, (C F₀)⁻¹ * C pY, (C F₀)⁻¹ * C pZ] := by
      rw [Fintype.linearIndependent_iff]
      intro f hf
      have h2 : C F₀ * (∑ k : Fin 3, f k • ![(C F₀)⁻¹ * C pX, (C F₀)⁻¹ * C pY, (C F₀)⁻¹ * C pZ] k) = 0 := by
        rw [hf, Matrix.mul_zero]
      have h3 : ∑ k : Fin 3, f k • ![C pX, C pY, C pZ] k = 0 := by
        simpa [Fin.sum_univ_three, Matrix.mul_add, Matrix.mul_smul, ← Matrix.mul_assoc, hF₀invR] using h2
      exact (Fintype.linearIndependent_iff.mp hCLin) f h3
    obtain ⟨γc, hRsc⟩ := qmat_scalar_of_commute_three hLIinv (hCommR pX) (hCommR pY) (hCommR pZ)
    have hDiffC : ∀ E : QMat, A i E - A j E = (γc - mu) • C E := by
      intro E
      have h1 := hRight E
      rw [hRsc, Matrix.mul_smul, Matrix.mul_one] at h1
      calc A i E - A j E = (A i E - A j E + mu • C E) - mu • C E := by abel
        _ = γc • C E - mu • C E := by rw [h1]
        _ = (γc - mu) • C E := by ext p q; simp; ring
    -- Show `γc - mu` is real by taking adjoint on Hermitian `pX`:
    have hReal : star (γc - mu) = γc - mu := by
      have h1 := hDiffC pX
      have hAdj : (A i pX - A j pX)ᴴ = A i pX - A j pX := by
        rw [Matrix.conjTranspose_sub, ← alphaDiag_conjTranspose g i, ← alphaDiag_conjTranspose g j, hpXh.eq]
      have h2 : star (γc - mu) • C pX = (γc - mu) • C pX := by
        calc star (γc - mu) • C pX = star (γc - mu) • (C pX)ᴴ := by rw [hCXh.eq]
          _ = ((γc - mu) • C pX)ᴴ := by rw [Matrix.conjTranspose_smul]
          _ = (A i pX - A j pX)ᴴ := by rw [← h1]
          _ = A i pX - A j pX := hAdj
          _ = (γc - mu) • C pX := h1
      have hCXne : C pX ≠ 0 := fun h0 => by
        have := (Fintype.linearIndependent_iff.mp hCLin) ![1, 0, 0] (by simp [Fin.sum_univ_three, h0]) 0
        exact one_ne_zero this
      have hSub0 : (star (γc - mu) - (γc - mu)) • C pX = 0 := by rw [sub_smul, h2, sub_self]
      exact sub_eq_zero.mp ((smul_eq_zero.mp hSub0).resolve_right hCXne)
    refine ⟨(γc - mu).re, fun E => ?_⟩
    have hEqRe : (((γc - mu).re : ℝ) : ℂ) = γc - mu := by
      apply Complex.ext
      · simp
      · have hIm := congrArg Complex.im hReal
        simp only [Complex.star_def, Complex.conj_im] at hIm
        simp only [Complex.ofReal_im]
        linarith
    rw [hEqRe]; exact hDiffC E
  -- 4. Pick an active edge `(i₀, j₀)` and build `N` on the connected component of `i₀`:
  have hExEdge : ∃ i₀ j₀ : BusLabel B, H i₀ j₀ ≠ 0 := by
    by_contra hall; push_neg at hall; apply hne; ext i j; exact hall i j
  obtain ⟨i₀, j₀, hHi₀j₀⟩ := hExEdge
  have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hHi₀j₀ (hd i₀)
  have hCXne : C pX ≠ 0 := fun h0 => by
    have := (Fintype.linearIndependent_iff.mp hCLin) ![1, 0, 0] (by simp [Fin.sum_univ_three, h0]) 0
    exact one_ne_zero this
  have hExEnt : ∃ p₀ q₀ : Qubit, C pX p₀ q₀ ≠ 0 := by
    by_contra hall; push_neg at hall; apply hCXne; ext p q; exact hall p q
  obtain ⟨p₀, q₀, hpq₀⟩ := hExEnt
  let AdjR : BusLabel B → BusLabel B → Prop := fun x y => H x y ≠ 0
  let Comp : Set (BusLabel B) := { x | Relation.ReflTransGen AdjR i₀ x }
  let β : BusLabel B → ℂ := fun x => (A x pX p₀ q₀ - A i₀ pX p₀ q₀) / C pX p₀ q₀
  have hCompDiff : ∀ x : BusLabel B, x ∈ Comp →
      (star (β x) = β x) ∧ ∀ E : QMat, A x E = A i₀ E + β x • C E := by
    intro x hx
    induction hx with
    | refl =>
      refine ⟨by simp [β], fun E => by simp [β]⟩
    | @tail y z _ hyz ih =>
      obtain ⟨hβyR, hAy⟩ := ih
      obtain ⟨γ, hγ⟩ := hEdgeDiff z y (by
        have hS : H z y = star (H y z) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq z) y).symm
        rw [hS]; exact star_ne_zero.mpr hyz)
      have hAz : ∀ E : QMat, A z E = A i₀ E + (β y + ((γ : ℝ) : ℂ)) • C E := fun E => by
        have h1 := hγ E
        have h2 := hAy E
        calc A z E = A y E + (A z E - A y E) := by abel
          _ = A y E + ((γ : ℝ) : ℂ) • C E := by rw [h1]
          _ = (A i₀ E + β y • C E) + ((γ : ℝ) : ℂ) • C E := by rw [h2]
          _ = A i₀ E + (β y + ((γ : ℝ) : ℂ)) • C E := by rw [add_smul, add_assoc]
      have hβzEq : β z = β y + ((γ : ℝ) : ℂ) := by
        have h1 := congrFun (congrFun (hAz pX) p₀) q₀
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1
        have h2 : A z pX p₀ q₀ - A i₀ pX p₀ q₀ = (β y + ((γ : ℝ) : ℂ)) * C pX p₀ q₀ := by
          linear_combination h1
        simp only [β, h2, mul_div_cancel_right₀ _ hpq₀]
      refine ⟨?_, fun E => by rw [hβzEq]; exact hAz E⟩
      rw [hβzEq, star_add, hβyR, Complex.star_def, Complex.conj_ofReal]
  -- Define Hermitian `N : CMatrix Comp Comp` with `N x y = if x = y then β x else H x y`:
  let N : CMatrix Comp Comp := fun x y => if x = y then β x.1 else H x.1 y.1
  have hNh : N.IsHermitian := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Matrix.conjTranspose_apply, N]
    by_cases hxy : (⟨x, hx⟩ : Comp) = ⟨y, hy⟩
    · obtain rfl : x = y := congrArg Subtype.val hxy
      simp [(hCompDiff x hx).1]
    · have hxy' : x ≠ y := fun h => hxy (Subtype.ext h)
      simp only [hxy, Ne.symm hxy, ↓reduceIte]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq x) y
  -- Spectral theorem on `N` gives 2 distinct eigenvalues `ν₁ ≠ ν₂` (since `N` is non-scalar: `N i₀ j₀ = H i₀ j₀ ≠ 0`!):
  have hExTwoEv : ∃ k₁ k₂ : Comp, hNh.eigenvalues k₁ ≠ hNh.eigenvalues k₂ := by
    by_contra hall; push_neg at hall
    have hi₀Mem : i₀ ∈ Comp := Relation.ReflTransGen.refl
    have hj₀Mem : j₀ ∈ Comp := Relation.ReflTransGen.single hHi₀j₀
    let c₀ : ℝ := hNh.eigenvalues ⟨i₀, hi₀Mem⟩
    have hAllEq : ∀ k : Comp, hNh.eigenvalues k = c₀ := fun k => hall k ⟨i₀, hi₀Mem⟩
    have hNsc : N = ((c₀ : ℝ) : ℂ) • (1 : CMatrix Comp Comp) := by
      rw [hNh.spectral_theorem, Unitary.conjStarAlgAut_apply]
      have hD : Matrix.diagonal (RCLike.ofReal ∘ hNh.eigenvalues) =
          ((c₀ : ℝ) : ℂ) • (1 : CMatrix Comp Comp) := by
        ext x y; by_cases h : x = y <;> simp [h, hAllEq]
      rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, ← Unitary.coe_star, Unitary.coe_mul_star_self]
    have hE := congrFun (congrFun hNsc ⟨i₀, hi₀Mem⟩) ⟨j₀, hj₀Mem⟩
    have hneSub : (⟨i₀, hi₀Mem⟩ : Comp) ≠ ⟨j₀, hj₀Mem⟩ := fun h => hij₀ (congrArg Subtype.val h)
    simp [N, hneSub] at hE
    exact hHi₀j₀ hE
  obtain ⟨k₁, k₂, hEvNe⟩ := hExTwoEv
  -- For ANY eigenvalue `ν = hNh.eigenvalues k`, `φ E := A i₀ E + ν • C E` is a unital `*`-homomorphism of `QMat`!
  have hEvalHom : ∀ k : Comp,
      let φ : QMat → QMat := fun E => A i₀ E + ((hNh.eigenvalues k : ℝ) : ℂ) • C E
      (∀ E F : QMat, φ (E + F) = φ E + φ F) ∧
      (∀ (c : ℂ) (E : QMat), φ (c • E) = c • φ E) ∧
      φ 1 = 1 ∧
      (∀ E F : QMat, φ (E * F) = φ E * φ F) ∧
      (∀ E : QMat, φ Eᴴ = (φ E)ᴴ) := by
    intro k
    let ν : ℂ := ((hNh.eigenvalues k : ℝ) : ℂ)
    let V : CMatrix Comp Comp := hNh.eigenvectorUnitary
    let u : Comp → ℂ := fun x => V x k
    have huUnit : star u ⬝ᵥ u = 1 := by
      simpa [u, dotProduct, Pi.star_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] using
        congrFun (congrFun (Unitary.coe_star_mul_self hNh.eigenvectorUnitary) k) k
    have hNu : N *ᵥ u = ν • u := by
      funext x
      have hSpec := hNh.spectral_theorem
      rw [Unitary.conjStarAlgAut_apply] at hSpec
      have hVmul : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hNh.eigenvectorUnitary.2
      have hNV : N * V = V * Matrix.diagonal (RCLike.ofReal ∘ hNh.eigenvalues) := by
        calc N * V = (V * Matrix.diagonal (RCLike.ofReal ∘ hNh.eigenvalues) * Vᴴ) * V :=
              congrArg (· * V) hSpec
          _ = V * Matrix.diagonal (RCLike.ofReal ∘ hNh.eigenvalues) * (Vᴴ * V) := by
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVmul, Matrix.mul_one]
      have hEq := congrFun (congrFun hNV x) k
      rw [Matrix.mul_diagonal] at hEq
      simpa [u, ν, Matrix.mulVec, dotProduct, Matrix.mul_apply, mul_comm] using hEq
    -- Lift `u` to `uFull : BusLabel B → ℂ` supported on `Comp`:
    let uFull : BusLabel B → ℂ := fun x => if hx : x ∈ Comp then u ⟨x, hx⟩ else 0
    have hAction : ∀ (E : QMat) (p q : Qubit) (x : Comp),
        ∑ y : BusLabel B, (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, x.1) (q, y) * uFull y =
          (A i₀ E p q + ν * C E p q) * u x := by
      intro E p q x
      have hSumComp : (∑ y : BusLabel B, (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, x.1) (q, y) * uFull y) =
          ∑ y : Comp, (if x = y then A x.1 E p q else C E p q * H x.1 y.1) * u y := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun y : BusLabel B => y ∈ Comp) Finset.univ)]
        · symm
          refine Finset.sum_bij (fun (y : Comp) _ => y.1)
            (fun y _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, y.2⟩)
            (fun y₁ _ y₂ _ h => Subtype.ext h)
            (fun y hy => ⟨⟨y, (Finset.mem_filter.mp hy).2⟩, Finset.mem_univ _, rfl⟩)
            (fun y _ => ?_)
          rw [alpha_entry_decomp ctx hFull H hH hd hne hKern g hg E p q x.1 y.1]
          simp only [uFull, y.2, ↓reduceDIte]
          by_cases hxy : x = y
          · subst hxy; simp [A]
          · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
            simp [hxy, hxy', C]
        · intro y _ hy
          have hyC : y ∉ Comp := fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ y, h⟩)
          simp [uFull, hyC]
      rw [hSumComp]
      have hRewrite : ∀ y : Comp,
          (if x = y then A x.1 E p q else C E p q * H x.1 y.1) * u y =
            A i₀ E p q * (if x = y then u y else 0) + C E p q * (N x y * u y) := by
        intro y
        by_cases hxy : x = y
        · subst hxy
          have hAx := congrFun (congrFun ((hCompDiff x.1 x.2).2 E) p) q
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at hAx
          simp only [↓reduceIte, N, hAx]; ring
        · simp only [hxy, ↓reduceIte, N]; ring
      simp_rw [hRewrite, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h1 : (∑ y : Comp, if x = y then u y else 0) = u x := by
        rw [Finset.sum_eq_single x]
        · simp
        · intro y _ hyx; simp [Ne.symm hyx]
        · intro hm; exact (hm (Finset.mem_univ x)).elim
      have h2 : (∑ y : Comp, N x y * u y) = ν * u x := by
        simpa [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] using congrFun hNu x
      rw [h1, h2]; ring
    have hActionOut : ∀ (E : QMat) (p q : Qubit) (z : BusLabel B), z ∉ Comp →
        ∑ y : BusLabel B, (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) (p, z) (q, y) * uFull y = 0 := by
      intro E p q z hz
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hyC : y ∈ Comp
      · have hzy : z ≠ y := fun h => hz (h ▸ hyC)
        have hHz : H z y = 0 := by
          by_contra hne0
          have hHyz : H y z ≠ 0 := by
            have hS : H y z = star (H z y) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) z).symm
            rw [hS]; exact star_ne_zero.mpr hne0
          exact hz (Relation.ReflTransGen.tail hyC hHyz)
        rw [alpha_entry_decomp ctx hFull H hH hd hne hKern g hg E p q z y]
        simp [hzy, hHz]
      · simp [uFull, hyC]
    refine ⟨fun E F => by dsimp only [A, C]; rw [alphaDiag_add, alphaOff_add, smul_add]; abel,
      fun c E => by dsimp only [A, C]; rw [alphaDiag_smul, alphaOff_smul, smul_add, smul_comm],
      by dsimp only [A, C]; rw [alphaDiag_one g hgU.1, show alphaOff H g 1 = 0 from hC1, smul_zero, add_zero],
      fun E F => ?_,
      fun E => by
        dsimp only [A, C]
        rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
          alphaDiag_conjTranspose g i₀, alphaOff_conjTranspose H hH g]
        simp⟩
    -- Prove `φ (E * F) = φ E * φ F` using `α (E * F) (v ⊗ uFull) = α E (α F (v ⊗ uFull))`:
    have hHom : gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g =
        (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * (gᴴ * (F ⊗ₖ (1 : BusMat B)) * g) := by
      have hK : (E * F) ⊗ₖ (1 : BusMat B) = (E ⊗ₖ (1 : BusMat B)) * (F ⊗ₖ (1 : BusMat B)) := by
        rw [← Matrix.mul_kronecker_mul, Matrix.mul_one]
      calc gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g
          = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (1 * (F ⊗ₖ (1 : BusMat B)))) * g := by rw [hK, Matrix.one_mul]
        _ = gᴴ * ((E ⊗ₖ (1 : BusMat B)) * (g * gᴴ * (F ⊗ₖ (1 : BusMat B)))) * g := by rw [hgU.2]
        _ = _ := by simp only [Matrix.mul_assoc]
    -- Pick `x₀ : Comp` with `u x₀ ≠ 0`:
    obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Comp, u x₀ ≠ 0 := by
      by_contra h; push_neg at h
      have h0 : star u ⬝ᵥ u = 0 := Finset.sum_eq_zero fun x _ => by simp [h x]
      rw [h0] at huUnit; exact zero_ne_one huUnit
    ext p q
    have hLHS : ∑ y : BusLabel B, (gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g) (p, x₀.1) (q, y) * uFull y =
        (A i₀ (E * F) p q + ν * C (E * F) p q) * u x₀ := hAction (E * F) p q x₀
    have hRHS : ∑ y : BusLabel B, (gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g) (p, x₀.1) (q, y) * uFull y =
        ((A i₀ E + ν • C E) * (A i₀ F + ν • C F)) p q * u x₀ := by
      let ME : SiteGate B := gᴴ * (E ⊗ₖ (1 : BusMat B)) * g
      let MF : SiteGate B := gᴴ * (F ⊗ₖ (1 : BusMat B)) * g
      have hHom' : gᴴ * ((E * F) ⊗ₖ (1 : BusMat B)) * g = ME * MF := hHom
      rw [hHom']
      calc ∑ y : BusLabel B, (ME * MF) (p, x₀.1) (q, y) * uFull y
          = ∑ y : BusLabel B, ∑ a : Qubit, ∑ z : BusLabel B,
              ME (p, x₀.1) (a, z) * MF (a, z) (q, y) * uFull y := by
                refine Finset.sum_congr rfl fun y _ => ?_
                rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => Finset.sum_mul _ _ _
        _ = ∑ a : Qubit, ∑ z : BusLabel B,
              ME (p, x₀.1) (a, z) * (∑ y : BusLabel B, MF (a, z) (q, y) * uFull y) := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun z _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun y _ => by ring
        _ = ∑ a : Qubit, ∑ z : BusLabel B,
              ME (p, x₀.1) (a, z) * ((A i₀ F a q + ν * C F a q) * uFull z) := by
                refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
                by_cases hz : z ∈ Comp
                · simp only [uFull, hz, ↓reduceDIte]
                  rw [hAction F a q ⟨z, hz⟩]
                · rw [hActionOut F a q z hz]
                  simp [uFull, hz]
        _ = ∑ a : Qubit, (A i₀ F a q + ν * C F a q) *
              (∑ z : BusLabel B, ME (p, x₀.1) (a, z) * uFull z) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => by ring
        _ = ∑ a : Qubit, (A i₀ F a q + ν * C F a q) * ((A i₀ E p a + ν * C E p a) * u x₀) := by
                refine Finset.sum_congr rfl fun a _ => by rw [hAction E p a x₀]
        _ = ((A i₀ E + ν • C E) * (A i₀ F + ν • C F)) p q * u x₀ := by
                rw [Matrix.mul_apply, Finset.sum_mul]
                refine Finset.sum_congr rfl fun a _ => by
                  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]; ring
    have hEq := hLHS.symm.trans hRHS
    have hCancel := mul_right_cancel₀ hx₀ hEq
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hCancel
  -- 5. Apply `qmat_unital_star_hom_inner` to `k₁` and `k₂` and get a non-scalar `P ∈ ker C`!
  obtain ⟨hA1, hS1, hO1, hM1, hSt1⟩ := hEvalHom k₁
  obtain ⟨hA2, hS2, hO2, hM2, hSt2⟩ := hEvalHom k₂
  obtain ⟨U₁, hU₁L, hU₁R, hφ₁⟩ := qmat_unital_star_hom_inner
    (fun E => A i₀ E + ((hNh.eigenvalues k₁ : ℝ) : ℂ) • C E) hA1 hS1 hO1 hM1 hSt1
  obtain ⟨U₂, hU₂L, hU₂R, hφ₂⟩ := qmat_unital_star_hom_inner
    (fun E => A i₀ E + ((hNh.eigenvalues k₂ : ℝ) : ℂ) • C E) hA2 hS2 hO2 hM2 hSt2
  let W : QMat := U₁ * U₂ᴴ
  have hWUnit : Wᴴ * W = 1 ∧ W * Wᴴ = 1 := by
    constructor
    · calc Wᴴ * W = U₂ * (U₁ᴴ * U₁) * U₂ᴴ := by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hU₁L, Matrix.mul_one, hU₂R]
    · calc W * Wᴴ = U₁ * (U₂ᴴ * U₂) * U₁ᴴ := by simp [W, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hU₂L, Matrix.mul_one, hU₁R]
  have hνDiff : ((hNh.eigenvalues k₁ : ℝ) : ℂ) - ((hNh.eigenvalues k₂ : ℝ) : ℂ) ≠ 0 := by
    intro h0; exact hEvNe (by exact_mod_cast sub_eq_zero.mp h0)
  have hCdiff : ∀ E : QMat, (((hNh.eigenvalues k₁ : ℝ) : ℂ) - ((hNh.eigenvalues k₂ : ℝ) : ℂ)) • C E =
      U₁ᴴ * E * U₁ - U₂ᴴ * E * U₂ := by
    intro E
    have h1 := hφ₁ E
    have h2 := hφ₂ E
    rw [sub_smul]
    calc ((hNh.eigenvalues k₁ : ℝ) : ℂ) • C E - ((hNh.eigenvalues k₂ : ℝ) : ℂ) • C E
        = (A i₀ E + ((hNh.eigenvalues k₁ : ℝ) : ℂ) • C E) - (A i₀ E + ((hNh.eigenvalues k₂ : ℝ) : ℂ) • C E) := by abel
      _ = U₁ᴴ * E * U₁ - U₂ᴴ * E * U₂ := by rw [h1, h2]
  -- Check if `W` is scalar: if so, `C E = 0` for all `E`, contradicting `hCne`!
  by_cases hWsc : ∃ c : ℂ, W = c • (1 : QMat)
  · obtain ⟨c, hc⟩ := hWsc
    have hU1eq : U₁ = c • U₂ := by
      calc U₁ = W * U₂ := by simp [W, Matrix.mul_assoc, hU₂L]
        _ = c • U₂ := by rw [hc, Matrix.smul_mul, Matrix.one_mul]
    have hc1 : star c * c = 1 := by
      have h1 := congrFun (congrFun hWUnit.1 0) 0
      simp [hc, Matrix.conjTranspose_smul] at h1
      simpa [mul_comm] using h1
    obtain ⟨E₀, hE₀⟩ := hCne
    apply hE₀
    have h0 := hCdiff E₀
    have hU1Conj : U₁ᴴ * E₀ * U₁ = U₂ᴴ * E₀ * U₂ := by
      rw [hU1eq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
        smul_smul, hc1, one_smul]
    rw [hU1Conj, sub_self] at h0
    exact (smul_eq_zero.mp h0).resolve_left hνDiff
  · -- Otherwise, either `W + Wᴴ` or `(-I) • (W - Wᴴ)` is a non-scalar Hermitian matrix commuting with `W`,
    -- hence lying in `ker C`!
    let K₁ : QMat := W + Wᴴ
    let K₂ : QMat := (-Complex.I) • (W - Wᴴ)
    have hCommK : ∀ K : QMat, W * K = K * W → C K = 0 := by
      intro K hWK
      have hConj : U₁ᴴ * K * U₁ = U₂ᴴ * K * U₂ := by
        have h1 : U₁ * U₂ᴴ * K = K * (U₁ * U₂ᴴ) := hWK
        calc U₁ᴴ * K * U₁ = U₁ᴴ * (K * (U₁ * U₂ᴴ)) * U₂ := by simp only [Matrix.mul_assoc, hU₂L, Matrix.mul_one]
          _ = U₁ᴴ * (U₁ * U₂ᴴ * K) * U₂ := by rw [← h1]
          _ = (U₁ᴴ * U₁) * U₂ᴴ * K * U₂ := by simp only [Matrix.mul_assoc]
          _ = U₂ᴴ * K * U₂ := by rw [hU₁L, Matrix.one_mul]
      have h0 := hCdiff K
      rw [hConj, sub_self] at h0
      exact (smul_eq_zero.mp h0).resolve_left hνDiff
    have hWK1 : W * K₁ = K₁ * W := by
      simp [K₁, Matrix.mul_add, Matrix.add_mul, hWUnit.1, hWUnit.2]
    have hWK2 : W * K₂ = K₂ * W := by
      simp [K₂, Matrix.mul_sub, Matrix.sub_mul, hWUnit.1, hWUnit.2]
    obtain ⟨c₁, hc₁⟩ := hOnlyScalar K₁ (hCommK K₁ hWK1)
    obtain ⟨c₂, hc₂⟩ := hOnlyScalar K₂ (hCommK K₂ hWK2)
    apply hWsc
    refine ⟨(c₁ + Complex.I * c₂) / 2, ?_⟩
    ext i j
    have e1 := congrFun (congrFun hc₁ i) j
    have e2 := congrFun (congrFun hc₂ i) j
    simp only [K₁, K₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul] at e1 e2 ⊢
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have h2W : 2 * W i j = (c₁ + Complex.I * c₂) * (1 : QMat) i j := by
      calc 2 * W i j = (W i j + Wᴴ i j) + Complex.I * ((-Complex.I) * (W i j - Wᴴ i j)) := by
            linear_combination (W i j - Wᴴ i j) * hI2
        _ = c₁ * (1 : QMat) i j + Complex.I * (c₂ * (1 : QMat) i j) := by rw [e1, e2]
        _ = (c₁ + Complex.I * c₂) * (1 : QMat) i j := by ring
    linear_combination h2W / 2

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- A nontrivial Hermitian projection in `M₂(ℂ)` has an orthonormal eigenbasis `(u₀, u₁)` with
`P = |u₀⟩⟨u₀|` and `1 - P = |u₁⟩⟨u₁|`. -/
lemma qmat_herm_proj_rank1 (P : QMat) (hPh : P.IsHermitian) (hP2 : P * P = P)
    (h0 : P ≠ 0) (h1 : P ≠ 1) :
    ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (∀ p q : Qubit, P p q = U p 0 * star (U q 0)) ∧
      (∀ p q : Qubit, ((1 : QMat) - P) p q = U p 1 * star (U q 1)) := by
  let V : QMat := hPh.eigenvectorUnitary
  have hVL : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hPh.eigenvectorUnitary.2
  have hVR : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hPh.eigenvectorUnitary.2
  have hSpec : P = V * Matrix.diagonal (RCLike.ofReal ∘ hPh.eigenvalues) * Vᴴ := by
    have hS := hPh.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at hS
    exact hS
  have hEv01 : ∀ k : Qubit, hPh.eigenvalues k = 0 ∨ hPh.eigenvalues k = 1 := by
    intro k
    have hD2 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) =
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) := by
      have hSq : Vᴴ * (P * P) * V = Vᴴ * P * V := by rw [hP2]
      have hConj : Vᴴ * P * V = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) := by
        calc Vᴴ * P * V = (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) * (Vᴴ * V) := by
              conv_lhs => rw [hSpec]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVL, Matrix.one_mul, Matrix.mul_one]
      have hConj2 : Vᴴ * (P * P) * V = (Vᴴ * P * V) * (Vᴴ * P * V) := by
        calc Vᴴ * (P * P) * V = Vᴴ * P * (1 * P) * V := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
          _ = Vᴴ * P * (V * Vᴴ * P) * V := by rw [hVR]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hConj2, hConj] at hSq; exact hSq
    have hk := congrFun (congrFun hD2 k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply] at hk
    have hkR : hPh.eigenvalues k * hPh.eigenvalues k = hPh.eigenvalues k := by
      exact_mod_cast hk
    have hFac : hPh.eigenvalues k * (hPh.eigenvalues k - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hFac with hz | ho
    · exact Or.inl hz
    · exact Or.inr (sub_eq_zero.mp ho)
  have hNotBoth0 : ¬ (hPh.eigenvalues 0 = 0 ∧ hPh.eigenvalues 1 = 0) := by
    rintro ⟨he0, he1⟩
    apply h0
    rw [hSpec]
    have hD0 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [he0, he1]
    rw [hD0, Matrix.mul_zero, Matrix.zero_mul]
  have hNotBoth1 : ¬ (hPh.eigenvalues 0 = 1 ∧ hPh.eigenvalues 1 = 1) := by
    rintro ⟨he0, he1⟩
    apply h1
    rw [hSpec]
    have hD1 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hPh.eigenvalues) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [he0, he1]
    rw [hD1, Matrix.mul_one, hVR]
  rcases hEv01 0 with he0 | he0 <;> rcases hEv01 1 with he1 | he1
  · exact (hNotBoth0 ⟨he0, he1⟩).elim
  · -- Swap columns of `V`: col 0 is `V · 1`, col 1 is `V · 0`
    let S : QMat := Matrix.of fun i j => if i ≠ j then 1 else 0
    let U : QMat := V * S
    have hS : Sᴴ * S = 1 ∧ S * Sᴴ = 1 := by
      constructor <;> (ext i j; fin_cases i <;> fin_cases j <;> simp [S, Matrix.mul_apply, Fin.sum_univ_two])
    refine ⟨U, ?_, ?_, ?_, ?_⟩
    · calc Uᴴ * U = Sᴴ * (Vᴴ * V) * S := by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hVL, Matrix.mul_one, hS.1]
    · calc U * Uᴴ = V * (S * Sᴴ) * Vᴴ := by simp [U, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hS.2, Matrix.mul_one, hVR]
    · intro p q
      have hP := congrFun (congrFun hSpec p) q
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1] at hP
      simp [U, S, Matrix.mul_apply, Fin.sum_univ_two, hP]
    · intro p q
      have hP := congrFun (congrFun hSpec p) q
      have hI := congrFun (congrFun hVR p) q
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1] at hP hI
      simp [U, S, Matrix.mul_apply, Fin.sum_univ_two]
      linear_combination -hI - hP
  · -- Already ordered: eigenvalue 0 is `1`, eigenvalue 1 is `0`
    refine ⟨V, hVL, hVR, ?_, ?_⟩
    · intro p q
      have hP := congrFun (congrFun hSpec p) q
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1] at hP
      exact hP
    · intro p q
      have hP := congrFun (congrFun hSpec p) q
      have hI := congrFun (congrFun hVR p) q
      simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, he0, he1] at hP hI
      simp only [Matrix.sub_apply, Complex.star_def]
      linear_combination -hI - hP
  · exact (hNotBoth1 ⟨he0, he1⟩).elim

/-- Canonical block-controlled gate `gateHat` for Theorem A Case 2 (`alphaOff H g ≠ 0`). -/
noncomputable def gateHat (H : BusMat B) (U₀ U₁ : QMat) (W_act : BusMat B)
    (U_inact : BusLabel B → QMat) : SiteGate B :=
  fun (p, i) (q, j) =>
    if IsActive H i ∧ IsActive H j then
      (if i = j then U₀ p 0 * star (U₁ q 0) else 0) + U₀ p 1 * star (U₁ q 1) * W_act i j
    else if ¬ IsActive H i ∧ i = j then
      U_inact i p q
    else 0

/-- **Theorem A, Case 2 (`singleGate_normalForm_C_ne_zero`):**
When `alphaOff H g ≠ 0` on an `r_op = 4` slice-full gate `localLiftA g ∈ ctx.G`, `g` factors as
`g = (1 ⊗ₖ W_g) * gateHat H U₀ U₁ W_act U_inact`, where `W_act` is unitary on active vertices with
`W_act i j = c_norm * (if i = j then a i else H i j)` (`c_norm > 0`), `(a i).im = (a j).im` on every
active edge, and `W_g`, `U₀`, `U₁`, `U_inact k` are unitary. -/
lemma singleGate_normalForm_C_ne_zero (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hCne : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0) :
    ∃ (U₀ U₁ : QMat) (c_norm : ℝ) (a : BusLabel B → ℂ)
      (W_act W_g : BusMat B) (U_inact : BusLabel B → QMat),
      0 < c_norm ∧
      U₀ᴴ * U₀ = 1 ∧ U₀ * U₀ᴴ = 1 ∧
      U₁ᴴ * U₁ = 1 ∧ U₁ * U₁ᴴ = 1 ∧
      W_actᴴ * W_act = 1 ∧ W_act * W_actᴴ = 1 ∧
      W_gᴴ * W_g = 1 ∧ W_g * W_gᴴ = 1 ∧
      (∀ k, ¬ IsActive H k → (U_inact k)ᴴ * U_inact k = 1 ∧ U_inact k * (U_inact k)ᴴ = 1) ∧
      (∀ i j, W_act i j =
        if IsActive H i ∧ IsActive H j then
          ((c_norm : ℝ) : ℂ) * (if i = j then a i else H i j)
        else if i = j then 1 else 0) ∧
      (∀ i j, H i j ≠ 0 → (a i).im = (a j).im) ∧
      g = ((1 : QMat) ⊗ₖ W_g) * gateHat H U₀ U₁ W_act U_inact := by
  have hgU := localLiftA_unitary_pair ctx g hg
  let C := alphaOff H g
  let A := alphaDiag g
  -- 1. Extract non-scalar Hermitian `M ∈ ker C` and diagonalize it to get `U₀` and basis `{P₀, P₁, S, Sᴴ}`:
  obtain ⟨M, hMh, hCM0, hMns⟩ := alphaOff_exists_hermitian_nonscalar_ker ctx hFull H hH hd hne hKern g hg hCne
  let U₀ : QMat := hMh.eigenvectorUnitary
  have hU₀L : U₀ᴴ * U₀ = 1 := Matrix.mem_unitaryGroup_iff'.mp hMh.eigenvectorUnitary.2
  have hU₀R : U₀ * U₀ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hMh.eigenvectorUnitary.2
  have hSpecM : M = U₀ * Matrix.diagonal (RCLike.ofReal ∘ hMh.eigenvalues) * U₀ᴴ := by
    have hS := hMh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hS; exact hS
  have hEvNe : hMh.eigenvalues 0 ≠ hMh.eigenvalues 1 := by
    intro heq
    apply hMns
    refine ⟨((hMh.eigenvalues 0 : ℝ) : ℂ), ?_⟩
    conv_lhs => rw [hSpecM]
    have hD : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hMh.eigenvalues) = ((hMh.eigenvalues 0 : ℝ) : ℂ) • (1 : QMat) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [heq]
    rw [hD, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hU₀R]
  let E00 : QMat := Matrix.of fun p q => if p = 0 ∧ q = 0 then 1 else 0
  let E11 : QMat := Matrix.of fun p q => if p = 1 ∧ q = 1 then 1 else 0
  let E01 : QMat := Matrix.of fun p q => if p = 0 ∧ q = 1 then 1 else 0
  let E10 : QMat := Matrix.of fun p q => if p = 1 ∧ q = 0 then 1 else 0
  let P₀ : QMat := U₀ * E00 * U₀ᴴ
  let P₁ : QMat := U₀ * E11 * U₀ᴴ
  let S : QMat := U₀ * E01 * U₀ᴴ
  have hSadj : Sᴴ = U₀ * E10 * U₀ᴴ := by
    have hE01h : E01ᴴ = E10 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E01, E10]
    simp [S, Matrix.conjTranspose_mul, Matrix.mul_assoc, hE01h]
  have hP₀h : P₀.IsHermitian := by
    change P₀ᴴ = P₀
    have hE00h : E00ᴴ = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00]
    simp [P₀, Matrix.conjTranspose_mul, Matrix.mul_assoc, hE00h]
  have hP₁h : P₁.IsHermitian := by
    change P₁ᴴ = P₁
    have hE11h : E11ᴴ = E11 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E11]
    simp [P₁, Matrix.conjTranspose_mul, Matrix.mul_assoc, hE11h]
  have hP₀addP₁ : P₀ + P₁ = 1 := by
    have hE : E00 + E11 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11]
    calc P₀ + P₁ = U₀ * (E00 + E11) * U₀ᴴ := by simp [P₀, P₁, Matrix.mul_add, Matrix.add_mul]
      _ = 1 := by rw [hE, Matrix.mul_one, hU₀R]
  have hP₀mulP₀ : P₀ * P₀ = P₀ := by
    have hE : E00 * E00 = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, Matrix.mul_apply]
    calc P₀ * P₀ = U₀ * E00 * (U₀ᴴ * U₀) * E00 * U₀ᴴ := by simp [P₀, Matrix.mul_assoc]
      _ = U₀ * (E00 * E00) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = P₀ := by rw [hE]
  have hP₀S : P₀ * S = S := by
    have hE : E00 * E01 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply]
    calc P₀ * S = U₀ * E00 * (U₀ᴴ * U₀) * E01 * U₀ᴴ := by simp [P₀, S, Matrix.mul_assoc]
      _ = U₀ * (E00 * E01) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = S := by rw [hE]
  have hSP₀ : S * P₀ = 0 := by
    have hE : E01 * E00 = 0 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, Matrix.mul_apply]
    calc S * P₀ = U₀ * E01 * (U₀ᴴ * U₀) * E00 * U₀ᴴ := by simp [P₀, S, Matrix.mul_assoc]
      _ = U₀ * (E01 * E00) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = 0 := by rw [hE, Matrix.mul_zero, Matrix.zero_mul]
  have hSP₁ : S * P₁ = S := by
    have hE : E01 * E11 = E01 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E01, Matrix.mul_apply]
    calc S * P₁ = U₀ * E01 * (U₀ᴴ * U₀) * E11 * U₀ᴴ := by simp [P₁, S, Matrix.mul_assoc]
      _ = U₀ * (E01 * E11) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = S := by rw [hE]
  have hSSh : S * Sᴴ = P₀ := by
    have hE : E01 * E10 = E00 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E01, E10, Matrix.mul_apply]
    calc S * Sᴴ = U₀ * E01 * (U₀ᴴ * U₀) * E10 * U₀ᴴ := by rw [hSadj]; simp [S, Matrix.mul_assoc]
      _ = U₀ * (E01 * E10) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = P₀ := by rw [hE]
  have hShS : Sᴴ * S = P₁ := by
    have hE : E10 * E01 = E11 := by ext i j; fin_cases i <;> fin_cases j <;> simp [E11, E01, E10, Matrix.mul_apply]
    calc Sᴴ * S = U₀ * E10 * (U₀ᴴ * U₀) * E01 * U₀ᴴ := by rw [hSadj]; simp [S, Matrix.mul_assoc]
      _ = U₀ * (E10 * E01) * U₀ᴴ := by rw [hU₀L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      _ = P₁ := by rw [hE]
  have hEdecomp : ∀ E : QMat,
      let Et := U₀ᴴ * E * U₀
      E = Et 0 0 • P₀ + Et 1 1 • P₁ + Et 0 1 • S + Et 1 0 • Sᴴ := by
    intro E
    let Et := U₀ᴴ * E * U₀
    have hEt : Et = Et 0 0 • E00 + Et 1 1 • E11 + Et 0 1 • E01 + Et 1 0 • E10 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [E00, E11, E01, E10]
    calc E = (U₀ * U₀ᴴ) * E * (U₀ * U₀ᴴ) := by rw [hU₀R, Matrix.one_mul, Matrix.mul_one]
      _ = U₀ * Et * U₀ᴴ := by simp [Et, Matrix.mul_assoc]
      _ = U₀ * (Et 0 0 • E00 + Et 1 1 • E11 + Et 0 1 • E01 + Et 1 0 • E10) * U₀ᴴ := by rw [← hEt]
      _ = Et 0 0 • P₀ + Et 1 1 • P₁ + Et 0 1 • S + Et 1 0 • Sᴴ := by
            rw [hSadj]; simp [P₀, P₁, S, Matrix.mul_add, Matrix.add_mul]
  -- Show `C P₀ = 0`, `C P₁ = 0`, and `C S ≠ 0`:
  have hC1 : C 1 = 0 := alphaOff_one H hd g hgU.1
  have hCP₀ : C P₀ = 0 := by
    let l0 : ℂ := ((hMh.eigenvalues 0 : ℝ) : ℂ)
    let l1 : ℂ := ((hMh.eigenvalues 1 : ℝ) : ℂ)
    have hMcomb : M = l0 • P₀ + l1 • P₁ := by
      have hD : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hMh.eigenvalues) = l0 • E00 + l1 • E11 := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [l0, l1, E00, E11]
      rw [hSpecM, hD]; simp [P₀, P₁, Matrix.mul_add, Matrix.add_mul]
    have hDiffNe : l0 - l1 ≠ 0 := by
      intro h0
      have hEq : ((hMh.eigenvalues 0 : ℝ) : ℂ) = ((hMh.eigenvalues 1 : ℝ) : ℂ) := sub_eq_zero.mp h0
      exact hEvNe (by exact_mod_cast hEq)
    have hP₀expr : (l0 - l1) • P₀ = M + (-l1) • (1 : QMat) := by
      ext p q
      have h1 := congrFun (congrFun hMcomb p) q
      have h2 := congrFun (congrFun hP₀addP₁ p) q
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h1 h2 ⊢
      rw [h1, ← h2]; ring
    have h0 : (l0 - l1) • C P₀ = 0 := by
      calc (l0 - l1) • C P₀ = C ((l0 - l1) • P₀) := (alphaOff_smul H g _ _).symm
        _ = C (M + (-l1) • (1 : QMat)) := by rw [hP₀expr]
        _ = C M + (-l1) • C 1 := by dsimp only [C]; rw [alphaOff_add, alphaOff_smul]
        _ = 0 := by rw [show C M = 0 from hCM0, hC1, smul_zero, add_zero]
    exact (smul_eq_zero.mp h0).resolve_left hDiffNe
  have hCP₁ : C P₁ = 0 := by
    have h0 : C P₀ + C P₁ = 0 := by dsimp only [C]; rw [← alphaOff_add, hP₀addP₁]; exact hC1
    rw [hCP₀, zero_add] at h0; exact h0
  have hCSne : C S ≠ 0 := by
    intro hCS0
    obtain ⟨E₀, hE₀⟩ := hCne
    apply hE₀
    have hCSh0 : C Sᴴ = 0 := by dsimp only [C]; rw [alphaOff_conjTranspose H hH g, show alphaOff H g S = 0 from hCS0, Matrix.conjTranspose_zero]
    have hdE := hEdecomp E₀
    dsimp only at hdE
    change C E₀ = 0
    rw [hdE]
    simp only [C, alphaOff_add, alphaOff_smul, show alphaOff H g P₀ = 0 from hCP₀,
      show alphaOff H g P₁ = 0 from hCP₁, show alphaOff H g S = 0 from hCS0,
      show alphaOff H g Sᴴ = 0 from hCSh0, smul_zero, add_zero]
  -- 2. On EVERY active vertex `i`, `A i P₀` is the SAME rank-1 projection `|u₀⟩⟨u₀|`, and `C S = c_norm |u₀⟩⟨u₁|`:
  have hExEdge : ∃ i₀ j₀ : BusLabel B, H i₀ j₀ ≠ 0 := by
    by_contra hall; push_neg at hall; apply hne; ext i j; exact hall i j
  obtain ⟨i₀, j₀, hHi₀j₀⟩ := hExEdge
  have hActiveProp : ∀ i : BusLabel B, IsActive H i →
      (A i P₀).IsHermitian ∧ A i P₀ * A i P₀ = A i P₀ ∧ A i P₀ * C S = C S ∧ C S * A i P₀ = 0 ∧
      A i P₀ ≠ 0 ∧ A i P₀ ≠ 1 := by
    intro i ⟨j, hHij⟩
    have hij : i ≠ j := by rintro rfl; exact hHij (hd i)
    have hHji : H j i ≠ 0 := by
      have hS : H j i = star (H i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
      rw [hS]; exact star_ne_zero.mpr hHij
    have hAh : (A i P₀).IsHermitian := by
      change (A i P₀)ᴴ = A i P₀; rw [← alphaDiag_conjTranspose g i, hP₀h.eq]
    have hA2 : A i P₀ * A i P₀ = A i P₀ := by
      have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern g hg i P₀ P₀
      rw [hP₀mulP₀, show alphaOff H g P₀ = 0 from hCP₀, Matrix.zero_mul, smul_zero, add_zero] at h1
      exact h1.symm
    have hLeft : A i P₀ * C S = C S := by
      have h1 := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg i j hij P₀ S
      rw [hP₀S, show alphaOff H g P₀ = 0 from hCP₀, Matrix.zero_mul, add_zero, Matrix.zero_mul,
        smul_zero, add_zero] at h1
      have h2 := congrArg (fun M => (H i j)⁻¹ • M) h1
      simp only [smul_smul, inv_mul_cancel₀ hHij, one_smul] at h2
      exact h2.symm
    have hRight : C S * A i P₀ = 0 := by
      have h1 := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg j i hij.symm S P₀
      have hC0 : alphaOff H g 0 = 0 := by have h := alphaOff_smul H g 0 0; simpa using h
      rw [hSP₀, hC0, smul_zero, show alphaOff H g P₀ = 0 from hCP₀, Matrix.mul_zero, zero_add, Matrix.mul_zero,
        smul_zero, add_zero] at h1
      exact (smul_eq_zero.mp h1.symm).resolve_left hHji
    have hne0 : A i P₀ ≠ 0 := fun h0 => by rw [h0, Matrix.zero_mul] at hLeft; exact hCSne hLeft.symm
    have hne1 : A i P₀ ≠ 1 := fun h1 => by rw [h1, Matrix.mul_one] at hRight; exact hCSne hRight
    exact ⟨hAh, hA2, hLeft, hRight, hne0, hne1⟩
  have hAct0 : IsActive H i₀ := ⟨j₀, hHi₀j₀⟩
  obtain ⟨hAi₀h, hAi₀2, hAi₀L, _, hAi₀0, hAi₀1⟩ := hActiveProp i₀ hAct0
  obtain ⟨U₁_raw, hU1rL, hU1rR, hAi₀P₀, hAi₀P₁⟩ := qmat_herm_proj_rank1 (A i₀ P₀) hAi₀h hAi₀2 hAi₀0 hAi₀1
  have hA_const : ∀ i : BusLabel B, IsActive H i → A i P₀ = A i₀ P₀ := by
    intro i hi
    obtain ⟨hAih, hAi2, hAiL, _, hAi0, hAi1⟩ := hActiveProp i hi
    obtain ⟨Wi, hWiL, _, hAiP₀, _⟩ := qmat_herm_proj_rank1 (A i P₀) hAih hAi2 hAi0 hAi1
    -- Pick a nonzero column `v` of `C S`:
    obtain ⟨p₀, q₀, hpq₀⟩ : ∃ p q : Qubit, C S p q ≠ 0 := by
      by_contra h; push_neg at h; apply hCSne; ext p q; exact h p q
    let v : Qubit → ℂ := fun p => C S p q₀
    have hv_ne : v ≠ 0 := fun h0 => hpq₀ (congrFun h0 p₀)
    let w : Qubit → ℂ := fun p => Wi p 0
    let u₀ : Qubit → ℂ := fun p => U₁_raw p 0
    have hw_eq : ∀ p, v p = (∑ a, star (w a) * v a) * w p := fun p => by
      have h1 := congrFun (congrFun hAiL p) q₀
      simp only [Matrix.mul_apply, hAiP₀] at h1
      calc v p = ∑ a : Qubit, w p * star (w a) * v a := h1.symm
        _ = (∑ a : Qubit, star (w a) * v a) * w p := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    have hu_eq : ∀ p, v p = (∑ a, star (u₀ a) * v a) * u₀ p := fun p => by
      have h1 := congrFun (congrFun hAi₀L p) q₀
      simp only [Matrix.mul_apply, hAi₀P₀] at h1
      calc v p = ∑ a : Qubit, u₀ p * star (u₀ a) * v a := h1.symm
        _ = (∑ a : Qubit, star (u₀ a) * v a) * u₀ p := by rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => by ring
    let cw : ℂ := ∑ a, star (w a) * v a
    let cu : ℂ := ∑ a, star (u₀ a) * v a
    have hcw : cw ≠ 0 := fun h0 => hv_ne (funext fun p => by rw [hw_eq p]; change cw * w p = 0; rw [h0, zero_mul])
    have hcu : cu ≠ 0 := fun h0 => hv_ne (funext fun p => by rw [hu_eq p]; change cu * u₀ p = 0; rw [h0, zero_mul])
    let α : ℂ := cu / cw
    have hw_smul : ∀ p, w p = α * u₀ p := fun p => by
      have h1 : cw * w p = cu * u₀ p := (hw_eq p).symm.trans (hu_eq p)
      have h2 : cw * (w p - α * u₀ p) = 0 := by
        calc cw * (w p - α * u₀ p) = cw * w p - (cw * (cu / cw)) * u₀ p := by dsimp only [α]; ring
          _ = cw * w p - cu * u₀ p := by rw [mul_div_cancel₀ _ hcw]
          _ = 0 := sub_eq_zero.mpr h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hcw)
    have hw_norm : ∑ p : Qubit, star (w p) * w p = 1 := by
      simpa [w, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hWiL 0) 0
    have hu_norm : ∑ p : Qubit, star (u₀ p) * u₀ p = 1 := by
      simpa [u₀, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU1rL 0) 0
    have hα_unit : star α * α = 1 := by
      have h1 : ∑ p : Qubit, star (w p) * w p = (star α * α) * ∑ p : Qubit, star (u₀ p) * u₀ p := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => by rw [hw_smul p, star_mul]; ring
      rw [hw_norm, hu_norm, mul_one] at h1; exact h1.symm
    ext p q
    rw [hAiP₀ p q, hAi₀P₀ p q]
    change w p * star (w q) = u₀ p * star (u₀ q)
    rw [hw_smul p, hw_smul q, star_mul]
    calc α * u₀ p * (star (u₀ q) * star α) = (star α * α) * (u₀ p * star (u₀ q)) := by ring
      _ = u₀ p * star (u₀ q) := by rw [hα_unit, one_mul]
  -- Compute `C S = c • |u₀⟩⟨u₁|` and absorb phase of `c` into column 1 of `U₁`:
  have hCS_proj : A i₀ P₀ * C S * ((1 : QMat) - A i₀ P₀) = C S := by
    have hR0 : C S * A i₀ P₀ = 0 := (hActiveProp i₀ hAct0).2.2.2.1
    rw [Matrix.mul_sub, Matrix.mul_one, hAi₀L, hR0, sub_zero]
  let c_raw : ℂ := ∑ a : Qubit, ∑ b : Qubit, star (U₁_raw a 0) * C S a b * U₁_raw b 1
  have hCS_raw : ∀ p q : Qubit, C S p q = c_raw * U₁_raw p 0 * star (U₁_raw q 1) := by
    intro p q
    have h1 := congrFun (congrFun hCS_proj p) q
    rw [Matrix.mul_apply] at h1
    simp_rw [Matrix.mul_apply, hAi₀P₀, hAi₀P₁] at h1
    calc C S p q = ∑ b : Qubit, (∑ a : Qubit, U₁_raw p 0 * star (U₁_raw a 0) * C S a b) *
            (U₁_raw b 1 * star (U₁_raw q 1)) := h1.symm
      _ = c_raw * U₁_raw p 0 * star (U₁_raw q 1) := by
            simp only [c_raw, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring
  have hc_raw_ne : c_raw ≠ 0 := fun h0 => hCSne (by ext p q; rw [hCS_raw p q, h0, zero_mul, zero_mul]; rfl)
  let c_norm : ℝ := ‖c_raw‖
  have hc_pos : 0 < c_norm := norm_pos_iff.mpr hc_raw_ne
  have hc_norm_ne : ((c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  let phase : ℂ := c_raw / ((c_norm : ℝ) : ℂ)
  have hphase_unit : star phase * phase = 1 := by
    have hns : ((Complex.normSq c_raw : ℝ) : ℂ) = ((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ) := by
      have : Complex.normSq c_raw = c_norm * c_norm := by
        rw [Complex.normSq_eq_norm_sq, sq]
      exact_mod_cast this
    have hmul : star c_raw * c_raw = ((Complex.normSq c_raw : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    simp only [phase, star_div₀, Complex.star_def, Complex.conj_ofReal]
    rw [div_mul_div_comm, ← Complex.star_def, hmul, hns]
    exact div_self (mul_ne_zero hc_norm_ne hc_norm_ne)
  let U₁ : QMat := fun p k => if k = 0 then U₁_raw p 0 else star phase * U₁_raw p 1
  have hU₁L : U₁ᴴ * U₁ = 1 := by
    ext j k
    have hOr := congrFun (congrFun hU1rL j) k
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at hOr ⊢
    fin_cases j <;> fin_cases k
    · simpa [U₁] using hOr
    · simp only [Fin.zero_eta, Fin.mk_one, U₁, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply, zero_ne_one] at hOr ⊢
      calc star (U₁_raw 0 0) * (star phase * U₁_raw 0 1) + star (U₁_raw 1 0) * (star phase * U₁_raw 1 1)
          = star phase * (star (U₁_raw 0 0) * U₁_raw 0 1 + star (U₁_raw 1 0) * U₁_raw 1 1) := by ring
        _ = 0 := by rw [hOr, mul_zero]
    · simp only [Fin.zero_eta, Fin.mk_one, U₁, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply, star_mul, star_star] at hOr ⊢
      calc star (U₁_raw 0 1) * phase * U₁_raw 0 0 + star (U₁_raw 1 1) * phase * U₁_raw 1 0
          = phase * (star (U₁_raw 0 1) * U₁_raw 0 0 + star (U₁_raw 1 1) * U₁_raw 1 0) := by ring
        _ = 0 := by rw [hOr, mul_zero]
    · simp only [Fin.mk_one, U₁, Fin.isValue, ↓reduceIte, one_ne_zero, Matrix.one_apply, star_mul, star_star] at hOr ⊢
      calc star (U₁_raw 0 1) * phase * (star phase * U₁_raw 0 1) +
              star (U₁_raw 1 1) * phase * (star phase * U₁_raw 1 1)
          = (star phase * phase) * (star (U₁_raw 0 1) * U₁_raw 0 1 + star (U₁_raw 1 1) * U₁_raw 1 1) := by ring
        _ = 1 := by rw [hphase_unit, hOr, mul_one]
  have hU₁R : U₁ * U₁ᴴ = 1 := mul_eq_one_comm.mp hU₁L
  have hAP₀_U₁ : ∀ i : BusLabel B, IsActive H i → ∀ p q : Qubit, A i P₀ p q = U₁ p 0 * star (U₁ q 0) := by
    intro i hi p q; rw [hA_const i hi, hAi₀P₀ p q]; simp [U₁]
  have hAP₁_U₁ : ∀ i : BusLabel B, IsActive H i → ∀ p q : Qubit, A i P₁ p q = U₁ p 1 * star (U₁ q 1) := by
    intro i hi p q
    have hAadd : A i P₀ + A i P₁ = 1 := by
      rw [← alphaDiag_add, hP₀addP₁, alphaDiag_one g hgU.1]
    have hP₁eq : A i P₁ = (1 : QMat) - A i₀ P₀ := by
      rw [← hA_const i hi]; exact eq_sub_of_add_eq' hAadd
    rw [hP₁eq, hAi₀P₁ p q]
    simp only [U₁, Fin.isValue, one_ne_zero, ↓reduceIte, star_mul, star_star]
    calc U₁_raw p 1 * star (U₁_raw q 1) = (star phase * phase) * (U₁_raw p 1 * star (U₁_raw q 1)) := by
          rw [hphase_unit, one_mul]
      _ = star phase * U₁_raw p 1 * (star (U₁_raw q 1) * phase) := by ring
  have hCS_U₁ : ∀ p q : Qubit, C S p q = ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) := by
    intro p q
    rw [hCS_raw p q]
    simp only [U₁, Fin.isValue, ↓reduceIte, one_ne_zero, star_mul, star_star]
    have hc_eq : c_raw = ((c_norm : ℝ) : ℂ) * phase := by
      simp only [phase, mul_div_cancel₀ _ hc_norm_ne]
    rw [hc_eq]; ring
  -- 3. For every active `i`, `A i S = (c_norm * a i) • |u₀⟩⟨u₁|`:
  let a : BusLabel B → ℂ := fun i =>
    (∑ x : Qubit, ∑ y : Qubit, star (U₁ x 0) * A i S x y * U₁ y 1) / ((c_norm : ℝ) : ℂ)
  have hAS_U₁ : ∀ i : BusLabel B, IsActive H i → ∀ p q : Qubit,
      A i S p q = ((c_norm : ℝ) : ℂ) * a i * U₁ p 0 * star (U₁ q 1) := by
    intro i hi p q
    have hL : A i P₀ * A i S = A i S := by
      have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern g hg i P₀ S
      rw [hP₀S, show alphaOff H g P₀ = 0 from hCP₀, Matrix.zero_mul, smul_zero, add_zero] at h1
      exact h1.symm
    have hR : A i S * A i P₁ = A i S := by
      have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern g hg i S P₁
      rw [hSP₁, show alphaOff H g P₁ = 0 from hCP₁, Matrix.mul_zero, smul_zero, add_zero] at h1
      exact h1.symm
    have hProj : A i P₀ * A i S * A i P₁ = A i S := by rw [hL, hR]
    have h1 := congrFun (congrFun hProj p) q
    rw [Matrix.mul_apply] at h1
    simp_rw [Matrix.mul_apply, hAP₀_U₁ i hi, hAP₁_U₁ i hi] at h1
    calc A i S p q = ∑ y : Qubit, (∑ x : Qubit, U₁ p 0 * star (U₁ x 0) * A i S x y) *
            (U₁ y 1 * star (U₁ q 1)) := h1.symm
      _ = ((c_norm : ℝ) : ℂ) * a i * U₁ p 0 * star (U₁ q 1) := by
            simp only [a, mul_div_cancel₀ _ hc_norm_ne, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
  -- 4. Define `W_act` and verify `W_act * W_actᴴ = 1`, `W_actᴴ * W_act = 1`, and `(a i).im = (a j).im`:
  let W_act : BusMat B := fun i j =>
    if IsActive H i ∧ IsActive H j then
      ((c_norm : ℝ) : ℂ) * (if i = j then a i else H i j)
    else if i = j then 1 else 0
  have hU₁col0 : ∑ p : Qubit, star (U₁ p 0) * U₁ p 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₁L 0) 0
  have hU₁col1 : ∑ p : Qubit, star (U₁ p 1) * U₁ p 1 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₁L 1) 1
  -- Helper: compute `(|u₀⟩⟨u₁| * |u₁⟩⟨u₀|)` and `(|u₁⟩⟨u₀| * |u₀⟩⟨u₁|)` entries
  have hP00_eq : ∀ (x y : ℂ), (Matrix.of fun p q => x * U₁ p 0 * star (U₁ q 1)) *
      (Matrix.of fun p q => y * U₁ p 1 * star (U₁ q 0)) =
      (x * y) • (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
    intro x y; ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ r : Qubit, x * U₁ p 0 * star (U₁ r 1) * (y * U₁ r 1 * star (U₁ q 0))
        = (x * y * (U₁ p 0 * star (U₁ q 0))) * ∑ r : Qubit, star (U₁ r 1) * U₁ r 1 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = x * y * (U₁ p 0 * star (U₁ q 0)) := by rw [hU₁col1, mul_one]
  have hP11_eq : ∀ (x y : ℂ), (Matrix.of fun p q => x * U₁ p 1 * star (U₁ q 0)) *
      (Matrix.of fun p q => y * U₁ p 0 * star (U₁ q 1)) =
      (x * y) • (Matrix.of fun p q => U₁ p 1 * star (U₁ q 1)) := by
    intro x y; ext p q
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
    calc ∑ r : Qubit, x * U₁ p 1 * star (U₁ r 0) * (y * U₁ r 0 * star (U₁ q 1))
        = (x * y * (U₁ p 1 * star (U₁ q 1))) * ∑ r : Qubit, star (U₁ r 0) * U₁ r 0 := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => by ring
      _ = x * y * (U₁ p 1 * star (U₁ q 1)) := by rw [hU₁col0, mul_one]
  have hP0_ne0 : (Matrix.of fun p q : Qubit => U₁ p 0 * star (U₁ q 0)) ≠ 0 := by
    intro h0
    have htr : ∑ p : Qubit, U₁ p 0 * star (U₁ p 0) = 0 :=
      Finset.sum_eq_zero fun p _ => congrFun (congrFun h0 p) p
    have h1 : ∑ p : Qubit, U₁ p 0 * star (U₁ p 0) = 1 := by
      simpa [mul_comm] using hU₁col0
    exact one_ne_zero (h1.symm.trans htr)
  have hP1_ne0 : (Matrix.of fun p q : Qubit => U₁ p 1 * star (U₁ q 1)) ≠ 0 := by
    intro h0
    have htr : ∑ p : Qubit, U₁ p 1 * star (U₁ p 1) = 0 :=
      Finset.sum_eq_zero fun p _ => congrFun (congrFun h0 p) p
    have h1 : ∑ p : Qubit, U₁ p 1 * star (U₁ p 1) = 1 := by
      simpa [mul_comm] using hU₁col1
    exact one_ne_zero (h1.symm.trans htr)
  have hASh_U₁ : ∀ i : BusLabel B, IsActive H i → ∀ p q : Qubit,
      A i Sᴴ p q = ((c_norm : ℝ) : ℂ) * star (a i) * U₁ p 1 * star (U₁ q 0) := by
    intro i hi p q
    dsimp only [A]
    rw [alphaDiag_conjTranspose g i S, Matrix.conjTranspose_apply, show alphaDiag g i S q p = _ from hAS_U₁ i hi q p]
    simp; ring
  have hCSh_U₁ : ∀ p q : Qubit, C Sᴴ p q = ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) := by
    intro p q
    dsimp only [C]
    rw [alphaOff_conjTranspose H hH g S, Matrix.conjTranspose_apply, show alphaOff H g S q p = _ from hCS_U₁ q p]
    simp; ring
  have hWactR : W_act * W_actᴴ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
    by_cases hi : IsActive H i
    · by_cases hj : IsActive H j
      · -- Both active: compare with `S * Sᴴ = P₀`!
        have hSum : ∑ k : BusLabel B, W_act i k * star (W_act j k) =
            ((c_norm : ℝ) : ℂ) ^ 2 *
              (if i = j then a i * star (a i) + (H * H) i i
               else H i j * (a i + star (a j)) + (H * H) i j) := by
          have hStep : ∀ k : BusLabel B, W_act i k * star (W_act j k) =
              if IsActive H k then
                ((c_norm : ℝ) : ℂ) ^ 2 *
                  ((if i = k then a i else H i k) * (if j = k then star (a j) else H k j))
              else 0 := by
            intro k
            by_cases hk : IsActive H k
            · simp only [W_act, hi, hj, hk, and_self, ↓reduceIte, star_mul, Complex.star_def, Complex.conj_ofReal]
              by_cases hjk : j = k
              · simp [hjk]; ring
              · have hHkj : (starRingEnd ℂ) (H j k) = H k j := by
                  simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq k) j
                simp [hjk, hHkj]; ring
            · have hik : i ≠ k := fun h => hk (h ▸ hi)
              simp [W_act, hi, hk, hik]
          simp_rw [hStep]
          by_cases hij : i = j
          · subst hij
            simp only [↓reduceIte, Matrix.mul_apply]
            have hSplit : ∑ k : BusLabel B, (if IsActive H k then ((c_norm : ℝ) : ℂ) ^ 2 *
                ((if i = k then a i else H i k) * (if i = k then star (a i) else H k i)) else 0) =
                ((c_norm : ℝ) : ℂ) ^ 2 * (a i * star (a i)) +
                ∑ k : BusLabel B, ((c_norm : ℝ) : ℂ) ^ 2 * (H i k * H k i) := by
              rw [← Finset.sum_add_sum_compl {i} (f := fun k => if IsActive H k then ((c_norm : ℝ) : ℂ) ^ 2 *
                ((if i = k then a i else H i k) * (if i = k then star (a i) else H k i)) else 0)]
              rw [← Finset.sum_add_sum_compl {i} (f := fun k => ((c_norm : ℝ) : ℂ) ^ 2 * (H i k * H k i))]
              simp only [Finset.sum_singleton, hi, ↓reduceIte, hd i, mul_zero, zero_add]
              congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hki : i ≠ k := by simpa [Finset.mem_compl, Finset.mem_singleton, eq_comm] using hk
              by_cases hActk : IsActive H k
              · simp [hActk, hki]
              · have hHik : H i k = 0 := by
                  by_contra hne0
                  have hHki : H k i ≠ 0 := by
                    have hS : H k i = star (H i k) := by
                      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k) i).symm
                    rw [hS]; exact star_ne_zero.mpr hne0
                  exact hActk ⟨i, hHki⟩
                simp [hActk, hHik]
            rw [hSplit, ← Finset.mul_sum]; ring
          · simp only [hij, ↓reduceIte, Matrix.mul_apply]
            have hSplit : ∑ k : BusLabel B, (if IsActive H k then ((c_norm : ℝ) : ℂ) ^ 2 *
                ((if i = k then a i else H i k) * (if j = k then star (a j) else H k j)) else 0) =
                ((c_norm : ℝ) : ℂ) ^ 2 * (H i j * (a i + star (a j))) +
                ∑ k : BusLabel B, ((c_norm : ℝ) : ℂ) ^ 2 * (H i k * H k j) := by
              let S2 : Finset (BusLabel B) := {i, j}
              rw [← Finset.sum_add_sum_compl S2 (f := fun k => if IsActive H k then ((c_norm : ℝ) : ℂ) ^ 2 *
                ((if i = k then a i else H i k) * (if j = k then star (a j) else H k j)) else 0)]
              rw [← Finset.sum_add_sum_compl S2 (f := fun k => ((c_norm : ℝ) : ℂ) ^ 2 * (H i k * H k j))]
              have hS2A : ∑ k ∈ S2, (if IsActive H k then ((c_norm : ℝ) : ℂ) ^ 2 *
                  ((if i = k then a i else H i k) * (if j = k then star (a j) else H k j)) else 0) =
                  ((c_norm : ℝ) : ℂ) ^ 2 * (H i j * (a i + star (a j))) := by
                simp only [S2, Finset.sum_pair hij, hi, hj, ↓reduceIte, hij, Ne.symm hij]; ring
              have hS2B : ∑ k ∈ S2, ((c_norm : ℝ) : ℂ) ^ 2 * (H i k * H k j) = 0 := by
                simp only [S2, Finset.sum_pair hij, hd i, hd j, mul_zero, zero_mul, add_zero]
              rw [hS2A, hS2B, zero_add]
              congr 1
              refine Finset.sum_congr rfl fun k hk => ?_
              have hki : i ≠ k := fun h => by subst h; simp [S2] at hk
              have hkj : j ≠ k := fun h => by subst h; simp [S2] at hk
              by_cases hActk : IsActive H k
              · simp [hActk, hki, hkj]
              · have hHik : H i k = 0 := by
                  by_contra hne0
                  have hHki : H k i ≠ 0 := by
                    have hS : H k i = star (H i k) := by
                      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k) i).symm
                    rw [hS]; exact star_ne_zero.mpr hne0
                  exact hActk ⟨i, hHki⟩
                simp [hActk, hHik]
            rw [hSplit, ← Finset.mul_sum]; ring
        rw [hSum]
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte]
          have hEq := alphaDiag_mul_eq ctx hFull H hH hd hne hKern g hg i S Sᴴ
          rw [hSSh] at hEq
          have hL : A i P₀ = Matrix.of fun p q => U₁ p 0 * star (U₁ q 0) := by ext p q; exact hAP₀_U₁ i hi p q
          have h1 : A i S * A i Sᴴ = (((c_norm : ℝ) : ℂ) * a i * (((c_norm : ℝ) : ℂ) * star (a i))) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
            rw [show A i S = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * a i) * U₁ p 0 * star (U₁ q 1) from by
              ext p q; exact hAS_U₁ i hi p q]
            rw [show A i Sᴴ = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * star (a i)) * U₁ p 1 * star (U₁ q 0) from by
              ext p q; exact hASh_U₁ i hi p q]
            exact hP00_eq _ _
          have h2 : C S * C Sᴴ = (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
            rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
              ext p q; exact hCS_U₁ p q]
            rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
              ext p q; exact hCSh_U₁ p q]
            exact hP00_eq _ _
          rw [show alphaDiag g i P₀ = Matrix.of fun p q => U₁ p 0 * star (U₁ q 0) from hL,
            show alphaDiag g i S * alphaDiag g i Sᴴ = _ from h1,
            show alphaOff H g S * alphaOff H g Sᴴ = _ from h2, smul_smul, ← add_smul] at hEq
          have hSub0 : (1 - (((c_norm : ℝ) : ℂ) * a i * (((c_norm : ℝ) : ℂ) * star (a i)) +
              (H * H) i i * (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)))) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) = 0 := by
            rw [sub_smul, one_smul, ← hEq, sub_self]
          have hSc := sub_eq_zero.mp ((smul_eq_zero.mp hSub0).resolve_right hP0_ne0)
          linear_combination -hSc
        · simp only [hij, ↓reduceIte]
          have hEq := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg i j hij S Sᴴ
          rw [hSSh, show alphaOff H g P₀ = 0 from hCP₀, smul_zero] at hEq
          have h1 : A i S * C Sᴴ = (((c_norm : ℝ) : ℂ) * a i * ((c_norm : ℝ) : ℂ)) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
            rw [show A i S = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * a i) * U₁ p 0 * star (U₁ q 1) from by
              ext p q; exact hAS_U₁ i hi p q]
            rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
              ext p q; exact hCSh_U₁ p q]
            exact hP00_eq _ _
          have h2 : C S * A j Sᴴ = (((c_norm : ℝ) : ℂ) * (((c_norm : ℝ) : ℂ) * star (a j))) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
            rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
              ext p q; exact hCS_U₁ p q]
            rw [show A j Sᴴ = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * star (a j)) * U₁ p 1 * star (U₁ q 0) from by
              ext p q; exact hASh_U₁ j hj p q]
            exact hP00_eq _ _
          have h3 : C S * C Sᴴ = (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) •
              (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
            rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
              ext p q; exact hCS_U₁ p q]
            rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
              ext p q; exact hCSh_U₁ p q]
            exact hP00_eq _ _
          rw [h1, h2, h3, ← add_smul, smul_smul, smul_smul, ← add_smul] at hEq
          have hSc := (smul_eq_zero.mp hEq.symm).resolve_right hP0_ne0
          linear_combination hSc
      · -- `i` active, `j` inactive: `i ≠ j` and every term in sum vanishes
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        simp only [hij, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hk : IsActive H k
        · have hjk : j ≠ k := fun h => hj (h ▸ hk)
          simp [W_act, hi, hj, hk, hjk]
        · have hik : i ≠ k := fun h => hk (h ▸ hi)
          simp [W_act, hi, hk, hik]
    · -- `i` inactive: only `k = i` survives in `W_act i k`
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij; simp [W_act, hi]
        · simp [W_act, hi, hij, Ne.symm hij]
      · intro k _ hki; simp [W_act, hi, Ne.symm hki]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hWactL : W_actᴴ * W_act = 1 := mul_eq_one_comm.mp hWactR
  -- Deduce `(a i).im = (a j).im` on every active edge `H i j ≠ 0` using `Sᴴ * S = P₁`:
  have hImConst : ∀ i j : BusLabel B, H i j ≠ 0 → (a i).im = (a j).im := by
    intro i j hHij
    have hij : i ≠ j := by rintro rfl; exact hHij (hd i)
    have hi : IsActive H i := ⟨j, hHij⟩
    have hHji : H j i ≠ 0 := by
      have hS : H j i = star (H i j) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
      rw [hS]; exact star_ne_zero.mpr hHij
    have hj : IsActive H j := ⟨i, hHji⟩
    -- From `S * Sᴴ = P₀` off-diagonal `(i, j)`: `H i j * (a i + star (a j)) + (H * H) i j = 0`:
    have hEq1 : H i j * (a i + star (a j)) + (H * H) i j = 0 := by
      have hEq := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg i j hij S Sᴴ
      rw [hSSh, show alphaOff H g P₀ = 0 from hCP₀, smul_zero] at hEq
      have h1 : A i S * C Sᴴ = (((c_norm : ℝ) : ℂ) * a i * ((c_norm : ℝ) : ℂ)) •
          (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
        rw [show A i S = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * a i) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hAS_U₁ i hi p q]
        rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hCSh_U₁ p q]
        exact hP00_eq _ _
      have h2 : C S * A j Sᴴ = (((c_norm : ℝ) : ℂ) * (((c_norm : ℝ) : ℂ) * star (a j))) •
          (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
        rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hCS_U₁ p q]
        rw [show A j Sᴴ = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * star (a j)) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hASh_U₁ j hj p q]
        exact hP00_eq _ _
      have h3 : C S * C Sᴴ = (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) •
          (Matrix.of fun p q => U₁ p 0 * star (U₁ q 0)) := by
        rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hCS_U₁ p q]
        rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hCSh_U₁ p q]
        exact hP00_eq _ _
      rw [h1, h2, h3, ← add_smul, smul_smul, smul_smul, ← add_smul] at hEq
      have hSc := (smul_eq_zero.mp hEq.symm).resolve_right hP0_ne0
      have hFac : (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) * (H i j * (a i + star (a j)) + (H * H) i j) = 0 := by
        linear_combination hSc
      exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hc_norm_ne hc_norm_ne)
    -- From `Sᴴ * S = P₁` off-diagonal `(i, j)`: `H i j * (star (a i) + a j) + (H * H) i j = 0`:
    have hEq2 : H i j * (star (a i) + a j) + (H * H) i j = 0 := by
      have hEq := alphaOff_mul_eq ctx hFull H hH hd hne hKern g hg i j hij Sᴴ S
      rw [hShS, show alphaOff H g P₁ = 0 from hCP₁, smul_zero] at hEq
      have h1 : A i Sᴴ * C S = (((c_norm : ℝ) : ℂ) * star (a i) * ((c_norm : ℝ) : ℂ)) •
          (Matrix.of fun p q => U₁ p 1 * star (U₁ q 1)) := by
        rw [show A i Sᴴ = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * star (a i)) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hASh_U₁ i hi p q]
        rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hCS_U₁ p q]
        exact hP11_eq _ _
      have h2 : C Sᴴ * A j S = (((c_norm : ℝ) : ℂ) * (((c_norm : ℝ) : ℂ) * a j)) •
          (Matrix.of fun p q => U₁ p 1 * star (U₁ q 1)) := by
        rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hCSh_U₁ p q]
        rw [show A j S = Matrix.of fun p q => (((c_norm : ℝ) : ℂ) * a j) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hAS_U₁ j hj p q]
        exact hP11_eq _ _
      have h3 : C Sᴴ * C S = (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) •
          (Matrix.of fun p q => U₁ p 1 * star (U₁ q 1)) := by
        rw [show C Sᴴ = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 1 * star (U₁ q 0) from by
          ext p q; exact hCSh_U₁ p q]
        rw [show C S = Matrix.of fun p q => ((c_norm : ℝ) : ℂ) * U₁ p 0 * star (U₁ q 1) from by
          ext p q; exact hCS_U₁ p q]
        exact hP11_eq _ _
      rw [h1, h2, h3, ← add_smul, smul_smul, smul_smul, ← add_smul] at hEq
      have hSc := (smul_eq_zero.mp hEq.symm).resolve_right hP1_ne0
      have hFac : (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ)) * (H i j * (star (a i) + a j) + (H * H) i j) = 0 := by
        linear_combination hSc
      exact (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero hc_norm_ne hc_norm_ne)
    have hDiff : H i j * ((a i - star (a i)) - (a j - star (a j))) = 0 := by
      linear_combination hEq1 - hEq2
    have hSub0 := (mul_eq_zero.mp hDiff).resolve_left hHij
    have hIm := congrArg Complex.im hSub0
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.zero_im] at hIm
    linarith
  -- 5. Extract inactive unitaries `U_inact k` via `qmat_unital_star_hom_inner`:
  have hInactEx : ∀ k : BusLabel B, ¬ IsActive H k →
      ∃ U : QMat, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧ ∀ E : QMat, A k E = Uᴴ * E * U := by
    intro k hk
    have hH2kk : (H * H) k k = 0 := by
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hHkl : H k l = 0 := by by_contra hne0; exact hk ⟨l, hne0⟩
      rw [hHkl, zero_mul]
    exact qmat_unital_star_hom_inner (A k)
      (alphaDiag_add g k) (alphaDiag_smul g k) (alphaDiag_one g hgU.1 k)
      (fun E F => by
        have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern g hg k E F
        rw [hH2kk, zero_smul, add_zero] at h1; exact h1)
      (alphaDiag_conjTranspose g k)
  let U_inact : BusLabel B → QMat := fun k =>
    if hk : ¬ IsActive H k then Classical.choose (hInactEx k hk) else 1
  have hU_inact_spec : ∀ k : BusLabel B, ¬ IsActive H k →
      (U_inact k)ᴴ * U_inact k = 1 ∧ U_inact k * (U_inact k)ᴴ = 1 ∧ ∀ E : QMat, A k E = (U_inact k)ᴴ * E * U_inact k := by
    intro k hk
    simpa [U_inact, hk] using Classical.choose_spec (hInactEx k hk)
  -- 6. Show `g_hat := gateHat H U₀ U₁ W_act U_inact` is unitary and matches `gᴴ (E ⊗ 1) g` for all `E`:
  let g_hat : SiteGate B := gateHat H U₀ U₁ W_act U_inact
  have hGH_conj : ∀ E : QMat, g_hatᴴ * (E ⊗ₖ (1 : BusMat B)) * g_hat = gᴴ * (E ⊗ₖ (1 : BusMat B)) * g := by
    intro E
    -- Compute `g_hatᴴ * (E ⊗ 1) * g_hat` directly in terms of `Et := U₀ᴴ * E * U₀`:
    let Et : QMat := U₀ᴴ * E * U₀
    ext ⟨p, i⟩ ⟨q, j⟩
    have hLHS : (g_hatᴴ * (E ⊗ₖ (1 : BusMat B)) * g_hat) (p, i) (q, j) =
        ∑ k : BusLabel B, ∑ a : Qubit, ∑ b : Qubit,
          star (g_hat (a, k) (p, i)) * E a b * g_hat (b, k) (q, j) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hInner : ∀ b : Qubit,
          (∑ x : Qubit, ∑ y : BusLabel B, star (g_hat (x, y) (p, i)) * (E x b * (if y = k then 1 else 0))) =
          ∑ a : Qubit, star (g_hat (a, k) (p, i)) * E a b := fun b => by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single k]
        · simp
        · intro y _ hyk; simp [hyk]
        · intro hm; exact (hm (Finset.mem_univ k)).elim
      simp_rw [hInner, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hLHS, alpha_entry_decomp ctx hFull H hH hd hne hKern g hg E p q i j]
    by_cases hi : IsActive H i
    · by_cases hj : IsActive H j
      · -- Both `i, j` active: only active `k` contribute to the sum
        have hTerm : ∀ k : BusLabel B,
            (∑ a : Qubit, ∑ b : Qubit, star (g_hat (a, k) (p, i)) * E a b * g_hat (b, k) (q, j)) =
            if IsActive H k then
              (if k = i then U₁ p 0 else 0) * (if k = j then star (U₁ q 0) else 0) * Et 0 0 +
              (if k = i then U₁ p 0 else 0) * (star (U₁ q 1) * W_act k j) * Et 0 1 +
              (U₁ p 1 * star (W_act k i)) * (if k = j then star (U₁ q 0) else 0) * Et 1 0 +
              (U₁ p 1 * star (W_act k i)) * (star (U₁ q 1) * W_act k j) * Et 1 1
            else 0 := by
          intro k
          by_cases hk : IsActive H k
          · simp only [hk, ↓reduceIte, g_hat, gateHat, hi, hj, and_self, star_add, star_mul, star_star]
            have hEt_def : ∀ r s : Qubit, Et r s = ∑ a : Qubit, ∑ b : Qubit, star (U₀ a r) * E a b * U₀ b s := by
              intro r s
              simp only [Et, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
              rw [Finset.sum_comm]
            simp only [hEt_def, Finset.mul_sum]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hki : k = i
            · subst hki
              by_cases hkj : k = j
              · subst hkj; simp; ring
              · simp [hkj]; ring
            · by_cases hkj : k = j
              · subst hkj; simp [hki]; ring
              · simp [hki, hkj]; ring
          · have hki : k ≠ i := fun h => hk (h ▸ hi)
            simp [g_hat, gateHat, hk, hki]
        simp_rw [hTerm]
        -- Evaluate the 4 sums over `k` using `W_actᴴ * W_act = 1`:
        have hS00 : (∑ k : BusLabel B, if IsActive H k then
            (if k = i then U₁ p 0 else 0) * (if k = j then star (U₁ q 0) else 0) * Et 0 0 else 0) =
            if i = j then Et 0 0 * (U₁ p 0 * star (U₁ q 0)) else 0 := by
          rw [Finset.sum_eq_single i]
          · by_cases hij : i = j
            · subst hij; simp [hi]; ring
            · simp [hi, hij]
          · intro k _ hki; simp [hki]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        have hS01 : (∑ k : BusLabel B, if IsActive H k then
            (if k = i then U₁ p 0 else 0) * (star (U₁ q 1) * W_act k j) * Et 0 1 else 0) =
            Et 0 1 * (U₁ p 0 * star (U₁ q 1) * W_act i j) := by
          rw [Finset.sum_eq_single i]
          · simp [hi]; ring
          · intro k _ hki; simp [hki]
          · intro hm; exact (hm (Finset.mem_univ i)).elim
        have hS10 : (∑ k : BusLabel B, if IsActive H k then
            (U₁ p 1 * star (W_act k i)) * (if k = j then star (U₁ q 0) else 0) * Et 1 0 else 0) =
            Et 1 0 * (U₁ p 1 * star (U₁ q 0) * star (W_act j i)) := by
          rw [Finset.sum_eq_single j]
          · simp [hj]; ring
          · intro k _ hkj; simp [hkj]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        have hS11 : (∑ k : BusLabel B, if IsActive H k then
            (U₁ p 1 * star (W_act k i)) * (star (U₁ q 1) * W_act k j) * Et 1 1 else 0) =
            if i = j then Et 1 1 * (U₁ p 1 * star (U₁ q 1)) else 0 := by
          have hW : ∑ k : BusLabel B, (if IsActive H k then star (W_act k i) * W_act k j else 0) =
              if i = j then 1 else 0 := by
            have h1 := congrFun (congrFun hWactL i) j
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at h1
            rw [← h1]
            refine Finset.sum_congr rfl fun k _ => ?_
            by_cases hk : IsActive H k
            · simp [hk]
            · have hki : k ≠ i := fun h => hk (h ▸ hi)
              simp [W_act, hk, hki]
          calc ∑ k : BusLabel B, (if IsActive H k then
                  (U₁ p 1 * star (W_act k i)) * (star (U₁ q 1) * W_act k j) * Et 1 1 else 0)
              = (Et 1 1 * (U₁ p 1 * star (U₁ q 1))) *
                  ∑ k : BusLabel B, (if IsActive H k then star (W_act k i) * W_act k j else 0) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => ?_
                    by_cases hk : IsActive H k <;> simp [hk]; ring
            _ = if i = j then Et 1 1 * (U₁ p 1 * star (U₁ q 1)) else 0 := by
                    rw [hW]; by_cases hij : i = j <;> simp [hij]
        have hSplit4 : (∑ k : BusLabel B, if IsActive H k then
            (if k = i then U₁ p 0 else 0) * (if k = j then star (U₁ q 0) else 0) * Et 0 0 +
            (if k = i then U₁ p 0 else 0) * (star (U₁ q 1) * W_act k j) * Et 0 1 +
            (U₁ p 1 * star (W_act k i)) * (if k = j then star (U₁ q 0) else 0) * Et 1 0 +
            (U₁ p 1 * star (W_act k i)) * (star (U₁ q 1) * W_act k j) * Et 1 1 else 0) =
            (if i = j then Et 0 0 * (U₁ p 0 * star (U₁ q 0)) else 0) +
            Et 0 1 * (U₁ p 0 * star (U₁ q 1) * W_act i j) +
            Et 1 0 * (U₁ p 1 * star (U₁ q 0) * star (W_act j i)) +
            (if i = j then Et 1 1 * (U₁ p 1 * star (U₁ q 1)) else 0) := by
          rw [← hS00, ← hS01, ← hS10, ← hS11]
          rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by by_cases hk : IsActive H k <;> simp [hk]
        rw [hSplit4]
        -- Expand RHS using `hEdecomp E`:
        have hDec := hEdecomp E
        dsimp only at hDec
        by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, W_act, hi, and_self, star_mul, Complex.star_def, Complex.conj_ofReal]
          have hAE : A i E = Et 0 0 • A i P₀ + Et 1 1 • A i P₁ + Et 0 1 • A i S + Et 1 0 • A i Sᴴ := by
            conv_lhs => rw [hDec]
            dsimp only [A, Et]; rw [alphaDiag_add, alphaDiag_add, alphaDiag_add,
              alphaDiag_smul, alphaDiag_smul, alphaDiag_smul, alphaDiag_smul]
          have hAEpq := congrFun (congrFun hAE p) q
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hAP₀_U₁ i hi, hAP₁_U₁ i hi,
            hAS_U₁ i hi, hASh_U₁ i hi] at hAEpq
          change _ = A i E p q
          rw [hAEpq]; simp only [Complex.star_def]; ring
        · simp only [hij, Ne.symm hij, ↓reduceIte, W_act, hi, hj, and_self, star_mul,
            Complex.star_def, Complex.conj_ofReal, zero_add, add_zero]
          have hHji_star : (starRingEnd ℂ) (H j i) = H i j := by
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq i) j
          have hCE : C E = Et 0 1 • C S + Et 1 0 • C Sᴴ := by
            conv_lhs => rw [hDec]
            dsimp only [C, Et]; rw [alphaOff_add, alphaOff_add, alphaOff_add,
              alphaOff_smul, alphaOff_smul, alphaOff_smul, alphaOff_smul,
              show alphaOff H g P₀ = 0 from hCP₀, show alphaOff H g P₁ = 0 from hCP₁]
            simp
          have hCEpq := congrFun (congrFun hCE p) q
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, hCS_U₁, hCSh_U₁] at hCEpq
          change _ = C E p q * H i j
          rw [hCEpq, hHji_star]; simp only [Complex.star_def]; ring
      · -- `i` active, `j` inactive: both sides `0`
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        have hHij : H i j = 0 := by
          by_contra hne0
          have hHji : H j i ≠ 0 := by
            have hS : H j i = star (H i j) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
            rw [hS]; exact star_ne_zero.mpr hne0
          exact hj ⟨i, hHji⟩
        simp only [hij, hHij, mul_zero, ↓reduceIte]
        refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        by_cases hk : IsActive H k
        · simp [g_hat, gateHat, hk, hj]
        · have hki : k ≠ i := fun h => hk (h ▸ hi)
          simp [g_hat, gateHat, hk, hki]
    · -- `i` inactive: only `k = i` can have nonzero `g_hat (a, k) (p, i)`
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst hij
          simp only [↓reduceIte, g_hat, gateHat, hi, and_self, not_false_eq_true]
          have hAi := congrFun (congrFun ((hU_inact_spec i hi).2.2 E) p) q
          change _ = A i E p q
          rw [hAi]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
          rw [Finset.sum_comm]
        · have hHij : H i j = 0 := by by_contra hne0; exact hi ⟨j, hne0⟩
          simp only [hij, hHij, mul_zero, ↓reduceIte]
          refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
          simp [g_hat, gateHat, hi, hij]
      · intro k _ hki
        refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
        simp [g_hat, gateHat, hi, hki]
      · intro hm; exact (hm (Finset.mem_univ i)).elim
  have hGH_L : g_hatᴴ * g_hat = 1 := by
    have h1 := hGH_conj 1
    rw [Matrix.one_kronecker_one, Matrix.mul_one, Matrix.mul_one, hgU.1] at h1
    exact h1
  have hGH_R : g_hat * g_hatᴴ = 1 := mul_eq_one_comm.mp hGH_L
  -- 7. Apply `eq_one_kronecker_of_commute_qubit` to `g * g_hatᴴ`:
  let Q : SiteGate B := g * g_hatᴴ
  have hQ_comm : ∀ E : QMat, Q * (E ⊗ₖ (1 : BusMat B)) = (E ⊗ₖ (1 : BusMat B)) * Q := by
    intro E
    have h1 : gᴴ * (E ⊗ₖ (1 : BusMat B)) * g = g_hatᴴ * (E ⊗ₖ (1 : BusMat B)) * g_hat := (hGH_conj E).symm
    calc Q * (E ⊗ₖ (1 : BusMat B))
        = g * (g_hatᴴ * (E ⊗ₖ (1 : BusMat B)) * g_hat) * g_hatᴴ := by
            simp only [Q, Matrix.mul_assoc, hGH_R, Matrix.mul_one]
      _ = g * (gᴴ * (E ⊗ₖ (1 : BusMat B)) * g) * g_hatᴴ := by rw [← h1]
      _ = (g * gᴴ) * (E ⊗ₖ (1 : BusMat B)) * (g * g_hatᴴ) := by simp only [Matrix.mul_assoc]
      _ = (E ⊗ₖ (1 : BusMat B)) * Q := by rw [hgU.2, Matrix.one_mul]
  let W_g : BusMat B := fun r s => Q (0, r) (0, s)
  have hWg_eq : Q = (1 : QMat) ⊗ₖ W_g := eq_one_kronecker_of_commute_qubit (fun E => (hQ_comm E).symm)
  have hWgL : W_gᴴ * W_g = 1 := by
    have hQunit : Qᴴ * Q = 1 := by
      calc Qᴴ * Q = g_hat * (gᴴ * g) * g_hatᴴ := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hgU.1, Matrix.mul_one, hGH_R]
    ext i j
    have h1 := congrFun (congrFun hQunit (0, i)) (0, j)
    rw [hWg_eq] at h1
    have hKh : ((1 : QMat) ⊗ₖ W_g)ᴴ = (1 : QMat) ⊗ₖ W_gᴴ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; by_cases ha : a₁ = a₂ <;> simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, ha, eq_comm]
    rw [hKh, ← Matrix.mul_kronecker_mul, Matrix.mul_one] at h1
    simpa [Matrix.kroneckerMap_apply, Matrix.one_apply] using h1
  have hWgR : W_g * W_gᴴ = 1 := mul_eq_one_comm.mp hWgL
  have hg_fac : g = ((1 : QMat) ⊗ₖ W_g) * g_hat := by
    calc g = Q * g_hat := by simp only [Q, Matrix.mul_assoc, hGH_L, Matrix.mul_one]
      _ = ((1 : QMat) ⊗ₖ W_g) * g_hat := by rw [hWg_eq]
  exact ⟨U₀, U₁, c_norm, a, W_act, W_g, U_inact, hc_pos, hU₀L, hU₀R, hU₁L, hU₁R,
    hWactL, hWactR, hWgL, hWgR, fun k hk => ⟨(hU_inact_spec k hk).1, (hU_inact_spec k hk).2.1⟩,
    fun _ _ => rfl, hImConst, hg_fac⟩

/-! ### `ctx.swap` Mirror Bridge (`.siteB` ↔ `.siteA`) -/

lemma ctx_swap_fullAliceSpan (ctx : QuantumContext B)
    (hFullB : HasFullBobSliceSpan ctx.ω.matrix) :
    HasFullAliceSliceSpan ctx.swap.ω.matrix := by
  intro M
  obtain ⟨c, hc⟩ := hFullB M
  refine ⟨c, ?_⟩
  rw [hc]
  refine Finset.sum_congr rfl fun p _ => rfl

lemma ctx_swap_kern (ctx : QuantumContext B) (H : BusMat B)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0) :
    ∀ X, InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0 := by
  intro X
  have hTrEq (j : BusLabel B) :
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

lemma ctx_swap_liftA_mem (ctx : QuantumContext B) (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) :
    localLiftA h ∈ ctx.swap.G := by
  change swapWholeMatrix (localLiftA h) ∈ ctx.G
  have hEq : swapWholeMatrix (localLiftA h) = localLiftB h := by
    ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  rw [hEq]; exact hh

end SingleGateNormalForm

section BranchA

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- `H` is supported on a single undirected edge `{u, v}`. -/
def IsSingleEdge (H : BusMat B) : Prop :=
  ∃ u v : BusLabel B, u ≠ v ∧ ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
lemma not_singleEdge_exists_third_active_edge (H : BusMat B) (hd : ∀ i, H i i = 0)
    (hNotSE : ¬ IsSingleEdge H) {u v : BusLabel B} (hHuv : H u v ≠ 0) :
    ∃ x y : BusLabel B, H x y ≠ 0 ∧ ¬ ((x = u ∧ y = v) ∨ (x = v ∧ y = u)) := by
  have huv : u ≠ v := by rintro rfl; exact hHuv (hd u)
  by_contra h
  push_neg at h
  exact hNotSE ⟨u, v, huv, h⟩

omit [Nonempty B] in
/-- **Orthonormal Basis Lemma (`¬ IsSingleEdge H`):**
If `W : BusMat B` is unitary and every rank-1 row projector `M_r i j := star (W r i) * W r j` lies in
`𝒮_H`, then every `M_r` is purely diagonal (`W` is strictly bus-monomial). -/
lemma orthonormal_basis_inSH_monomial_of_not_singleEdge (H : BusMat B) (hH : H.IsHermitian)
    (hd : ∀ i, H i i = 0) (hNotSE : ¬ IsSingleEdge H)
    (W : BusMat B) (hWL : Wᴴ * W = 1)
    (hRowSH : ∀ r : BusLabel B, InSH H (fun i j => star (W r i) * W r j)) :
    ∀ r i j : BusLabel B, i ≠ j → star (W r i) * W r j = 0 := by
  -- Extract coefficients `(d r, c r)` for each `r`:
  let c : BusLabel B → ℂ := fun r => (Classical.choose_spec (hRowSH r)).choose
  have hRowEq : ∀ r i j : BusLabel B, i ≠ j → star (W r i) * W r j = c r * H i j := by
    intro r i j hij
    have hEq := Classical.choose_spec (Classical.choose_spec (hRowSH r))
    have hE := congrFun (congrFun hEq i) j
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hij, ↓reduceIte, zero_add,
      Matrix.smul_apply, smul_eq_mul] at hE
    exact hE
  -- Suppose for contradiction some `r₀` has `c r₀ ≠ 0`:
  by_contra hNot
  push_neg at hNot
  obtain ⟨r₀, i₀, j₀, hij₀, hne0⟩ := hNot
  have hcr₀ : c r₀ ≠ 0 := fun hc0 => hne0 (by rw [hRowEq r₀ i₀ j₀ hij₀, hc0, zero_mul])
  have hHi₀j₀ : H i₀ j₀ ≠ 0 := fun h0 => hne0 (by rw [hRowEq r₀ i₀ j₀ hij₀, h0, mul_zero])
  -- 1. Every active vertex `x` has `W r₀ x ≠ 0`:
  have hWr₀_act : ∀ x : BusLabel B, IsActive H x → W r₀ x ≠ 0 := by
    intro x ⟨y, hHxy⟩
    have hxy : x ≠ y := by rintro rfl; exact hHxy (hd x)
    have h1 : star (W r₀ x) * W r₀ y ≠ 0 := by
      rw [hRowEq r₀ x y hxy]; exact mul_ne_zero hcr₀ hHxy
    intro h0; apply h1; rw [h0, star_zero, zero_mul]
  -- 2. Therefore EVERY pair of distinct active vertices has `H x y ≠ 0`!
  have hComplete : ∀ x y : BusLabel B, IsActive H x → IsActive H y → x ≠ y → H x y ≠ 0 := by
    intro x y hx hy hxy hH0
    have h1 := hRowEq r₀ x y hxy
    rw [hH0, mul_zero] at h1
    rcases mul_eq_zero.mp h1 with hst | hw
    · exact hWr₀_act x hx (star_eq_zero.mp hst)
    · exact hWr₀_act y hy hw
  -- 3. By `¬ IsSingleEdge H`, there exist 3 distinct active vertices `a, b, c_v`:
  obtain ⟨x₁, y₁, hHx₁y₁, hNotPair⟩ := not_singleEdge_exists_third_active_edge H hd hNotSE hHi₀j₀
  have hx₁Act : IsActive H x₁ := ⟨y₁, hHx₁y₁⟩
  have hy₁Act : IsActive H y₁ := ⟨x₁, by
    have hS : H y₁ x₁ = star (H x₁ y₁) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y₁) x₁).symm
    rw [hS]; exact star_ne_zero.mpr hHx₁y₁⟩
  have hi₀Act : IsActive H i₀ := ⟨j₀, hHi₀j₀⟩
  have hj₀Act : IsActive H j₀ := ⟨i₀, by
    have hS : H j₀ i₀ = star (H i₀ j₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j₀) i₀).symm
    rw [hS]; exact star_ne_zero.mpr hHi₀j₀⟩
  have hExThird : ∃ k : BusLabel B, IsActive H k ∧ k ≠ i₀ ∧ k ≠ j₀ := by
    by_cases hx : x₁ ≠ i₀ ∧ x₁ ≠ j₀
    · exact ⟨x₁, hx₁Act, hx.1, hx.2⟩
    · by_cases hy : y₁ ≠ i₀ ∧ y₁ ≠ j₀
      · exact ⟨y₁, hy₁Act, hy.1, hy.2⟩
      · exfalso
        have hxy1 : x₁ ≠ y₁ := by rintro rfl; exact hHx₁y₁ (hd x₁)
        have hx' : x₁ = i₀ ∨ x₁ = j₀ := by tauto
        have hy' : y₁ = i₀ ∨ y₁ = j₀ := by tauto
        rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
        · exact hxy1 rfl
        · exact hNotPair (Or.inl ⟨rfl, rfl⟩)
        · exact hNotPair (Or.inr ⟨rfl, rfl⟩)
        · exact hxy1 rfl
  obtain ⟨k₀, hk₀Act, hk₀i, hk₀j⟩ := hExThird
  -- Now `i₀, j₀, k₀` are 3 distinct active vertices with `H i₀ j₀, H j₀ k₀, H i₀ k₀` all nonzero!
  have hHj₀k₀ : H j₀ k₀ ≠ 0 := hComplete j₀ k₀ hj₀Act hk₀Act hk₀j.symm
  have hHi₀k₀ : H i₀ k₀ ≠ 0 := hComplete i₀ k₀ hi₀Act hk₀Act hk₀i.symm
  -- 4. For EVERY `r` with `c r ≠ 0`, `c r * (H i₀ j₀ * H j₀ k₀) = |W r j₀|² * H i₀ k₀`:
  have hTriple : ∀ r : BusLabel B, c r ≠ 0 →
      c r * (H i₀ j₀ * H j₀ k₀) = ((Complex.normSq (W r j₀) : ℝ) : ℂ) * H i₀ k₀ := by
    intro r hcr
    have h1 := hRowEq r i₀ j₀ hij₀
    have h2 := hRowEq r j₀ k₀ hk₀j.symm
    have h3 := hRowEq r i₀ k₀ hk₀i.symm
    have hMul : (star (W r i₀) * W r j₀) * (star (W r j₀) * W r k₀) =
        ((Complex.normSq (W r j₀) : ℝ) : ℂ) * (star (W r i₀) * W r k₀) := by
      have hns : W r j₀ * star (W r j₀) = ((Complex.normSq (W r j₀) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      calc (star (W r i₀) * W r j₀) * (star (W r j₀) * W r k₀)
          = (W r j₀ * star (W r j₀)) * (star (W r i₀) * W r k₀) := by ring
        _ = ((Complex.normSq (W r j₀) : ℝ) : ℂ) * (star (W r i₀) * W r k₀) := by rw [hns]
    rw [h1, h2, h3] at hMul
    have hFac : c r * (c r * (H i₀ j₀ * H j₀ k₀) - ((Complex.normSq (W r j₀) : ℝ) : ℂ) * H i₀ k₀) = 0 := by
      linear_combination hMul
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hcr)
  -- 5. Hence `∀ r, (c r / c r₀).re ≥ 0`, with `(c r₀ / c r₀).re = 1`, contradicting `∑ r, c r = 0`!
  have hWr₀j₀_pos : 0 < Complex.normSq (W r₀ j₀) := Complex.normSq_pos.mpr (hWr₀_act j₀ hj₀Act)
  have hRatioRe : ∀ r : BusLabel B, 0 ≤ (c r / c r₀).re := by
    intro r
    by_cases hcr : c r = 0
    · simp [hcr]
    · have ht1 := hTriple r hcr
      have ht0 := hTriple r₀ hcr₀
      have hRat : c r / c r₀ = ((Complex.normSq (W r j₀) / Complex.normSq (W r₀ j₀) : ℝ) : ℂ) := by
        have hDen : ((Complex.normSq (W r₀ j₀) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hWr₀j₀_pos.ne'
        have hProd : c r * (((Complex.normSq (W r₀ j₀) : ℝ) : ℂ) * H i₀ k₀) =
            c r₀ * (((Complex.normSq (W r j₀) : ℝ) : ℂ) * H i₀ k₀) := by
          calc c r * (((Complex.normSq (W r₀ j₀) : ℝ) : ℂ) * H i₀ k₀)
              = c r * (c r₀ * (H i₀ j₀ * H j₀ k₀)) := by rw [← ht0]
            _ = c r₀ * (c r * (H i₀ j₀ * H j₀ k₀)) := by ring
            _ = c r₀ * (((Complex.normSq (W r j₀) : ℝ) : ℂ) * H i₀ k₀) := by rw [ht1]
        have hCancel : c r * ((Complex.normSq (W r₀ j₀) : ℝ) : ℂ) =
            c r₀ * ((Complex.normSq (W r j₀) : ℝ) : ℂ) := by
          have h1 : (c r * ((Complex.normSq (W r₀ j₀) : ℝ) : ℂ) -
              c r₀ * ((Complex.normSq (W r j₀) : ℝ) : ℂ)) * H i₀ k₀ = 0 := by linear_combination hProd
          exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_right hHi₀k₀)
        rw [Complex.ofReal_div, div_eq_div_iff hcr₀ hDen]
        linear_combination hCancel
      rw [hRat, Complex.ofReal_re]
      exact div_nonneg (Complex.normSq_nonneg _) hWr₀j₀_pos.le
  have hSumC : ∑ r : BusLabel B, c r = 0 := by
    have h1 := congrFun (congrFun hWL i₀) j₀
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hij₀, ↓reduceIte] at h1
    have h2 : (∑ r : BusLabel B, c r) * H i₀ j₀ = 0 := by
      rw [Finset.sum_mul]
      calc ∑ r : BusLabel B, c r * H i₀ j₀
          = ∑ r : BusLabel B, star (W r i₀) * W r j₀ :=
              Finset.sum_congr rfl fun r _ => (hRowEq r i₀ j₀ hij₀).symm
        _ = 0 := h1
    exact (mul_eq_zero.mp h2).resolve_right hHi₀j₀
  have hSumZero : ∑ r : BusLabel B, (c r / c r₀).re = 0 := by
    have h1 : (∑ r : BusLabel B, c r / c r₀) = 0 := by
      rw [← Finset.sum_div, hSumC, zero_div]
    have h2 := congrArg Complex.re h1
    simpa [Complex.re_sum] using h2
  have hSumPos : 0 < ∑ r : BusLabel B, (c r / c r₀).re := by
    have hge : (c r₀ / c r₀).re ≤ ∑ r : BusLabel B, (c r / c r₀).re :=
      Finset.single_le_sum (fun r _ => hRatioRe r) (Finset.mem_univ r₀)
    have h1 : (c r₀ / c r₀).re = 1 := by rw [div_self hcr₀, Complex.one_re]
    linarith
  linarith

/-! ### `compressedEffect` for `.siteA` Gates (`popA`) -/

omit [Nonempty B] in
lemma compressedEffect_localLiftA_apply (ω : Matter) (g : SiteGate B) (r j i : BusLabel B) :
    compressedEffect ω (localLiftA g) r j i =
      ∑ a : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
        marginalA ω p₁ q₁ * star (g (a, r) (q₁, j)) * g (a, r) (p₁, i) := by
  simp only [compressedEffect, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hInner : ∀ (q₁ b₁ p₁ b₂ : Qubit),
      ((localLiftA g)ᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * localLiftA g) ((q₁, b₁), j) ((p₁, b₂), i) =
      if b₁ = b₂ then ∑ a : Qubit, star (g (a, r) (q₁, j)) * g (a, r) (p₁, i) else 0 := by
    intro q₁ b₁ p₁ b₂
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, Matrix.single, Matrix.of_apply, Prod.mk.injEq,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hS1 : ∀ (x₁ x₂ : Qubit) (k : BusLabel B),
        (∑ y₁ : Qubit, ∑ y₂ : Qubit, ∑ l : BusLabel B,
          star (localLiftA g ((y₁, y₂), l) ((q₁, b₁), j)) *
          ((if y₁ = x₁ ∧ y₂ = x₂ then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) =
        if k = r then star (localLiftA g ((x₁, x₂), r) ((q₁, b₁), j)) else 0 := by
      intro x₁ x₂ k
      rw [Finset.sum_eq_single x₁]
      · rw [Finset.sum_eq_single x₂]
        · rw [Finset.sum_eq_single r]
          · by_cases hkr : k = r
            · subst hkr; simp
            · simp [hkr, Ne.symm hkr]
          · intro l _ hlr; simp [Ne.symm hlr]
          · intro hm; exact (hm (Finset.mem_univ r)).elim
        · intro y₂ _ hy₂; refine Finset.sum_eq_zero fun l _ => by simp [hy₂]
        · intro hm; exact (hm (Finset.mem_univ x₂)).elim
      · intro y₁ _ hy₁; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy₁]
      · intro hm; exact (hm (Finset.mem_univ x₁)).elim
    simp_rw [hS1]
    have hS2 : ∀ (x₁ x₂ : Qubit),
        (∑ k : BusLabel B, (if k = r then star (localLiftA g ((x₁, x₂), r) ((q₁, b₁), j)) else 0) *
          localLiftA g ((x₁, x₂), k) ((p₁, b₂), i)) =
        star (localLiftA g ((x₁, x₂), r) ((q₁, b₁), j)) * localLiftA g ((x₁, x₂), r) ((p₁, b₂), i) := by
      intro x₁ x₂
      rw [Finset.sum_eq_single r]
      · simp
      · intro k _ hkr; simp [hkr]
      · intro hm; exact (hm (Finset.mem_univ r)).elim
    simp_rw [hS2]
    have hS3 : ∀ x₁ : Qubit,
        (∑ x₂ : Qubit, star (localLiftA g ((x₁, x₂), r) ((q₁, b₁), j)) *
          localLiftA g ((x₁, x₂), r) ((p₁, b₂), i)) =
        if b₁ = b₂ then star (g (x₁, r) (q₁, j)) * g (x₁, r) (p₁, i) else 0 := by
      intro x₁
      rw [Finset.sum_eq_single b₁]
      · by_cases hb : b₁ = b₂
        · subst hb; simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
        · simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hb]
      · intro x₂ _ hxb
        simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hxb]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    simp_rw [hS3]
    by_cases hb : b₁ = b₂ <;> simp [hb]
  simp_rw [hInner]
  calc ∑ p₁ : Qubit, ∑ b₂ : Qubit, ∑ q₁ : Qubit, ∑ b₁ : Qubit,
          ω (p₁, b₂) (q₁, b₁) * (if b₁ = b₂ then ∑ a : Qubit, star (g (a, r) (q₁, j)) * g (a, r) (p₁, i) else 0)
      = ∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ b₂ : Qubit,
          ω (p₁, b₂) (q₁, b₂) * (∑ a : Qubit, star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)) := by
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
            rw [Finset.sum_eq_single b₂]
            · simp
            · intro b₁ _ hb; simp [hb]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    _ = ∑ p₁ : Qubit, ∑ q₁ : Qubit,
          marginalA ω p₁ q₁ * (∑ a : Qubit, star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)) := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            rw [← Finset.sum_mul]; rfl
    _ = ∑ a : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
          marginalA ω p₁ q₁ * star (g (a, r) (q₁, j)) * g (a, r) (p₁, i) := by
            simp_rw [Finset.mul_sum]
            trans ∑ p₁ : Qubit, ∑ a : Qubit, ∑ q₁ : Qubit,
                marginalA ω p₁ q₁ * star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)
            · refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q₁ _ => by ring
            · rw [Finset.sum_comm]

lemma compressedEffect_localLiftA_inSH (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (r : BusLabel B) :
    InSH H (compressedEffect ctx.ω.matrix (localLiftA g) r) := by
  rw [inSH_iff_trace_zero_ker H hH hd hne]
  intro X hXd hHX
  exact (ctx.hAnn (localLiftA g) hg X ((hKern X).mpr ⟨hXd, hHX⟩)).2 r

lemma compressedEffect_localLiftA_sum_eq_one (ctx : QuantumContext B)
    (g : SiteGate B) (hgL : gᴴ * g = 1) :
    ∑ r : BusLabel B, compressedEffect ctx.ω.matrix (localLiftA g) r = 1 := by
  ext j i
  simp only [Matrix.sum_apply, compressedEffect_localLiftA_apply, Matrix.one_apply]
  have hTr : ∑ p₁ : Qubit, marginalA ctx.ω.matrix p₁ p₁ = 1 := by
    have h1 := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    exact h1
  calc ∑ r : BusLabel B, ∑ a : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
          marginalA ctx.ω.matrix p₁ q₁ * star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)
      = ∑ p₁ : Qubit, ∑ q₁ : Qubit, marginalA ctx.ω.matrix p₁ q₁ *
          (∑ a : Qubit, ∑ r : BusLabel B, star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)) := by
            rw [Finset.sum_comm]
            trans ∑ a : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit, ∑ r : BusLabel B,
                marginalA ctx.ω.matrix p₁ q₁ * star (g (a, r) (q₁, j)) * g (a, r) (p₁, i)
            · refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p₁ _ => ?_
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun q₁ _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
    _ = ∑ p₁ : Qubit, ∑ q₁ : Qubit, marginalA ctx.ω.matrix p₁ q₁ * (if q₁ = p₁ ∧ j = i then (1 : ℂ) else 0) := by
            refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
            congr 1
            have hU := congrFun (congrFun hgL (q₁, j)) (p₁, i)
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using hU
    _ = if j = i then 1 else 0 := by
            by_cases hji : j = i
            · subst hji
              simp only [↓reduceIte, and_true]
              trans ∑ p₁ : Qubit, marginalA ctx.ω.matrix p₁ p₁
              · refine Finset.sum_congr rfl fun p₁ _ => ?_
                rw [Finset.sum_eq_single p₁]
                · simp
                · intro q₁ _ hqp; simp [hqp]
                · intro hm; exact (hm (Finset.mem_univ p₁)).elim
              · exact hTr
            · simp [hji]

lemma compressedEffect_localLiftA_isHermitian (ctx : QuantumContext B) (g : SiteGate B) (r : BusLabel B) :
    (compressedEffect ctx.ω.matrix (localLiftA g) r).IsHermitian := by
  ext j i
  simp only [Matrix.conjTranspose_apply, compressedEffect_localLiftA_apply, star_sum, star_mul, star_star]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun q₁ _ => ?_
  have hMargH : star (marginalA ctx.ω.matrix q₁ p₁) = marginalA ctx.ω.matrix p₁ q₁ := by
    simp only [marginalA, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ctx.ω.positive.isHermitian.eq (p₁, b)) (q₁, b)
  rw [hMargH]; ring

/-! ### Theorem C (Case `C_g ≠ 0`) & Isolated-Edge Block Preservation -/

/-- **Theorem C (`popA_diag_and_activeDegOne_of_C_ne_zero`):**
When `¬ IsSingleEdge H` and `localLiftA g ∈ ctx.G` has `alphaOff H g ≠ 0`, then:
1. Every `compressedEffect ctx.ω.matrix (localLiftA g) r` is purely diagonal (`γ_r = 0`), AND
2. Every active connected component of `H` has size `2` (every active vertex has degree `1`), AND
3. `g` satisfies `PreservesHBlocks H (localLiftA g)` and `PreservesHBlocks H (localLiftA gᴴ)`. -/
def SameHBlock (H : BusMat B) (i j : BusLabel B) : Prop :=
  i = j ∨ H i j ≠ 0

def PreservesHBlocks (H : BusMat B) (U : Gate B) : Prop :=
  ∀ (x₁ x₂ : Path) (r₁ r₂ i₁ i₂ : BusLabel B),
    SameHBlock H r₁ r₂ →
    U (x₁, r₁) (x₂, i₁) ≠ 0 →
    ∀ (x₃ x₄ : Path), U (x₃, r₂) (x₄, i₂) ≠ 0 →
    SameHBlock H i₁ i₂

def PreservesDiag (U : Gate B) : Prop :=
  ∀ (x₁ x₂ : Path) (r i₁ i₂ : BusLabel B),
    U (x₁, r) (x₂, i₁) ≠ 0 →
    ∀ (x₃ x₄ : Path), U (x₃, r) (x₄, i₂) ≠ 0 →
    i₁ = i₂

omit [DecidableEq B] [Nonempty B] in
lemma preservesDiag_mul {U V : Gate B} (hU : PreservesDiag U) (hV : PreservesDiag V) :
    PreservesDiag (U * V) := by
  intro x₁ x₂ r i₁ i₂ h1 x₃ x₄ h2
  have hEx1 : ∃ ym : Whole (BusLabel B), U (x₁, r) ym ≠ 0 ∧ V ym (x₂, i₁) ≠ 0 := by
    by_contra h; push_neg at h; apply h1
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ym _ => ?_
    by_cases h0 : U (x₁, r) ym = 0
    · simp [h0]
    · simp [h ym h0]
  have hEx2 : ∃ ym : Whole (BusLabel B), U (x₃, r) ym ≠ 0 ∧ V ym (x₄, i₂) ≠ 0 := by
    by_contra h; push_neg at h; apply h2
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ym _ => ?_
    by_cases h0 : U (x₃, r) ym = 0
    · simp [h0]
    · simp [h ym h0]
  obtain ⟨⟨y₁, m₁⟩, hU1, hV1⟩ := hEx1
  obtain ⟨⟨y₂, m₂⟩, hU2, hV2⟩ := hEx2
  have hm : m₁ = m₂ := hU x₁ y₁ r m₁ m₂ hU1 x₃ y₂ hU2
  subst hm
  exact hV y₁ x₂ m₁ i₁ i₂ hV1 y₂ x₄ hV2

omit [DecidableEq B] [Nonempty B] in
lemma preservesHBlocks_mul {H : BusMat B} {U V : Gate B}
    (hU : PreservesHBlocks H U) (hV : PreservesHBlocks H V) :
    PreservesHBlocks H (U * V) := by
  intro x₁ x₂ r₁ r₂ i₁ i₂ hr h1 x₃ x₄ h2
  have hEx1 : ∃ ym : Whole (BusLabel B), U (x₁, r₁) ym ≠ 0 ∧ V ym (x₂, i₁) ≠ 0 := by
    by_contra h; push_neg at h; apply h1
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ym _ => ?_
    by_cases h0 : U (x₁, r₁) ym = 0
    · simp [h0]
    · simp [h ym h0]
  have hEx2 : ∃ ym : Whole (BusLabel B), U (x₃, r₂) ym ≠ 0 ∧ V ym (x₄, i₂) ≠ 0 := by
    by_contra h; push_neg at h; apply h2
    rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun ym _ => ?_
    by_cases h0 : U (x₃, r₂) ym = 0
    · simp [h0]
    · simp [h ym h0]
  obtain ⟨⟨y₁, m₁⟩, hU1, hV1⟩ := hEx1
  obtain ⟨⟨y₂, m₂⟩, hU2, hV2⟩ := hEx2
  exact hV y₁ x₂ m₁ m₂ i₁ i₂ (hU x₁ y₁ r₁ r₂ m₁ m₂ hr hU1 x₃ y₂ hU2) hV1 y₂ x₄ hV2

omit [Fintype B] [Nonempty B] in
lemma preservesDiag_one : PreservesDiag (1 : Gate B) := by
  intro x₁ x₂ r i₁ i₂ h1 x₃ x₄ h2
  have hE1 : r = i₁ := by
    by_contra hne; apply h1; simp [hne]
  have hE2 : r = i₂ := by
    by_contra hne; apply h2; simp [hne]
  exact hE1.symm.trans hE2

omit [Fintype B] [Nonempty B] in
lemma preservesHBlocks_one (H : BusMat B) : PreservesHBlocks H (1 : Gate B) := by
  intro x₁ x₂ r₁ r₂ i₁ i₂ hr h1 x₃ x₄ h2
  have hE1 : r₁ = i₁ := by by_contra hne; apply h1; simp [hne]
  have hE2 : r₂ = i₂ := by by_contra hne; apply h2; simp [hne]
  rwa [← hE1, ← hE2]

omit [Nonempty B] in
/-- Helper: 3 nonzero vectors in `ℂ²` cannot be pairwise orthogonal. -/
private lemma complex2_not_three_pairwise_orth {p₀ p₁ : ℝ} (hp₀ : 0 < p₀) (hp₁ : 0 < p₁)
    {u v : Fin 3 → ℂ}
    (hNZ : ∀ k : Fin 3, u k ≠ 0 ∨ v k ≠ 0)
    (hOrth : ∀ j k : Fin 3, j ≠ k →
      ((p₀ : ℝ) : ℂ) * star (u j) * u k + ((p₁ : ℝ) : ℂ) * star (v j) * v k = 0) : False := by
  have h01 := hOrth 0 1 (by decide)
  have h02 := hOrth 0 2 (by decide)
  have h12 := hOrth 1 2 (by decide)
  have hp0c : ((p₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp₀.ne'
  have hp1c : ((p₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp₁.ne'
  -- Eliminate `u 0` or `v 0` from `h01, h02` to get `(u 1 * v 2 - u 2 * v 1) = 0`:
  have hDet : u 1 * v 2 = u 2 * v 1 := by
    rcases hNZ 0 with hu0 | hv0
    · have h1 : ((p₀ : ℝ) : ℂ) * star (u 0) * (u 1 * v 2 - u 2 * v 1) = 0 := by
        linear_combination v 2 * h01 - v 1 * h02
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hp0c (star_ne_zero.mpr hu0)))
    · have h1 : ((p₁ : ℝ) : ℂ) * star (v 0) * (u 1 * v 2 - u 2 * v 1) = 0 := by
        linear_combination u 1 * h02 - u 2 * h01
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (mul_ne_zero hp1c (star_ne_zero.mpr hv0)))
  -- Now `(u 1, v 1)` and `(u 2, v 2)` are collinear AND orthogonal with positive weights `p₀, p₁ > 0`:
  rcases hNZ 1 with hu1 | hv1
  · have hMul : ((((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) * u 2) = 0 := by
      calc (((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) * u 2
          = u 1 * (((p₀ : ℝ) : ℂ) * star (u 1) * u 2) + ((p₁ : ℝ) : ℂ) * star (v 1) * (u 2 * v 1) := by ring
        _ = u 1 * (((p₀ : ℝ) : ℂ) * star (u 1) * u 2) + ((p₁ : ℝ) : ℂ) * star (v 1) * (u 1 * v 2) := by rw [← hDet]
        _ = u 1 * (((p₀ : ℝ) : ℂ) * star (u 1) * u 2 + ((p₁ : ℝ) : ℂ) * star (v 1) * v 2) := by ring
        _ = 0 := by rw [h12, mul_zero]
    have hPos : (((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) ≠ 0 := by
      intro h0
      have hRe := congrArg Complex.re h0
      have h1 : (star (u 1) * u 1).re = Complex.normSq (u 1) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have h2 : (star (v 1) * v 1).re = Complex.normSq (v 1) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hRe' : p₀ * Complex.normSq (u 1) + p₁ * Complex.normSq (v 1) = 0 := by
        simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2] using hRe
      have hA : 0 < p₀ * Complex.normSq (u 1) := mul_pos hp₀ (Complex.normSq_pos.mpr hu1)
      have hB : 0 ≤ p₁ * Complex.normSq (v 1) := mul_nonneg hp₁.le (Complex.normSq_nonneg _)
      linarith
    have hu2 : u 2 = 0 := (mul_eq_zero.mp hMul).resolve_left hPos
    have hv2 : v 2 = 0 := by
      rw [hu2, zero_mul] at hDet; exact (mul_eq_zero.mp hDet).resolve_left hu1
    rcases hNZ 2 with h | h <;> contradiction
  · have hMul : ((((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) * v 2) = 0 := by
      calc (((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) * v 2
          = ((p₀ : ℝ) : ℂ) * star (u 1) * (u 1 * v 2) + v 1 * (((p₁ : ℝ) : ℂ) * star (v 1) * v 2) := by ring
        _ = ((p₀ : ℝ) : ℂ) * star (u 1) * (u 2 * v 1) + v 1 * (((p₁ : ℝ) : ℂ) * star (v 1) * v 2) := by rw [hDet]
        _ = v 1 * (((p₀ : ℝ) : ℂ) * star (u 1) * u 2 + ((p₁ : ℝ) : ℂ) * star (v 1) * v 2) := by ring
        _ = 0 := by rw [h12, mul_zero]
    have hPos : (((p₀ : ℝ) : ℂ) * (star (u 1) * u 1) + ((p₁ : ℝ) : ℂ) * (star (v 1) * v 1)) ≠ 0 := by
      intro h0
      have hRe := congrArg Complex.re h0
      have h1 : (star (u 1) * u 1).re = Complex.normSq (u 1) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have h2 : (star (v 1) * v 1).re = Complex.normSq (v 1) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hRe' : p₀ * Complex.normSq (u 1) + p₁ * Complex.normSq (v 1) = 0 := by
        simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2] using hRe
      have hA : 0 ≤ p₀ * Complex.normSq (u 1) := mul_nonneg hp₀.le (Complex.normSq_nonneg _)
      have hB : 0 < p₁ * Complex.normSq (v 1) := mul_pos hp₁ (Complex.normSq_pos.mpr hv1)
      linarith
    have hv2 : v 2 = 0 := (mul_eq_zero.mp hMul).resolve_left hPos
    have hu2 : u 2 = 0 := by
      rw [hv2, mul_zero] at hDet; exact (mul_eq_zero.mp hDet.symm).resolve_right hv1
    rcases hNZ 2 with h | h <;> contradiction

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private def frobNormSq (X : QMat) : ℝ :=
  ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (X p q)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private noncomputable def frobNorm (X : QMat) : ℝ :=
  Real.sqrt (frobNormSq X)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNormSq_nonneg (X : QMat) : 0 ≤ frobNormSq X :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNormSq_eq_trace_re (X : QMat) : frobNormSq X = ((X * Xᴴ).trace).re := by
  rw [trace_mul_conjTranspose_eq_sum_normSq]
  simp [frobNormSq]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNorm_nonneg (X : QMat) : 0 ≤ frobNorm X := Real.sqrt_nonneg _

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNorm_sq (X : QMat) : frobNorm X ^ 2 = frobNormSq X :=
  Real.sq_sqrt (frobNormSq_nonneg X)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNorm_smul (c : ℂ) (X : QMat) : frobNorm (c • X) = ‖c‖ * frobNorm X := by
  have h1 : frobNormSq (c • X) = ‖c‖ ^ 2 * frobNormSq X := by
    simp only [frobNormSq, Matrix.smul_apply, smul_eq_mul, map_mul, Complex.normSq_eq_norm_sq,
      Finset.mul_sum]
  rw [frobNorm, h1, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]; rfl

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frob_inner_re_le (X Y : QMat) :
    ((X * Yᴴ).trace).re ≤ frobNorm X * frobNorm Y := by
  by_cases hY : frobNormSq Y = 0
  · have hY0 : Y = 0 := by
      have hT : (Y * Yᴴ).trace = 0 := by
        rw [trace_mul_conjTranspose_eq_sum_normSq]
        have : ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (Y p q) = 0 := hY
        exact_mod_cast this
      exact eq_zero_of_trace_mul_conjTranspose_eq_zero Y hT
    simp [hY0, Matrix.trace_zero, frobNorm, frobNormSq]
  · have hYpos : 0 < frobNormSq Y := lt_of_le_of_ne (frobNormSq_nonneg Y) (Ne.symm hY)
    let t : ℝ := ((X * Yᴴ).trace).re / frobNormSq Y
    have hNonneg : 0 ≤ frobNormSq (X - ((t : ℝ) : ℂ) • Y) := frobNormSq_nonneg _
    rw [frobNormSq_eq_trace_re] at hNonneg
    have hYX_re : ((Y * Xᴴ).trace).re = ((X * Yᴴ).trace).re := by
      have hAdj : (X * Yᴴ)ᴴ = Y * Xᴴ := by simp [Matrix.conjTranspose_mul]
      have hTr : (Y * Xᴴ).trace = star (X * Yᴴ).trace := by
        rw [← hAdj, Matrix.trace_conjTranspose]
      rw [hTr, Complex.star_def, Complex.conj_re]
    have hExp : (((X - ((t : ℝ) : ℂ) • Y) * (X - ((t : ℝ) : ℂ) • Y)ᴴ).trace).re =
        frobNormSq X - 2 * t * ((X * Yᴴ).trace).re + t ^ 2 * frobNormSq Y := by
      have hM : (X - ((t : ℝ) : ℂ) • Y) * (X - ((t : ℝ) : ℂ) • Y)ᴴ =
          X * Xᴴ - ((t : ℝ) : ℂ) • (X * Yᴴ) - ((t : ℝ) : ℂ) • (Y * Xᴴ) +
          ((t ^ 2 : ℝ) : ℂ) • (Y * Yᴴ) := by
        ext p q
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.conjTranspose_apply, Fin.sum_univ_two, star_sub, star_mul, Complex.star_def,
          Complex.conj_ofReal, smul_eq_mul, Complex.ofReal_pow]
        ring
      rw [hM, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_smul]
      simp only [Complex.add_re, Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, ← frobNormSq_eq_trace_re, hYX_re]
      ring
    rw [hExp] at hNonneg
    have hSq : ((X * Yᴴ).trace).re ^ 2 ≤ frobNormSq X * frobNormSq Y := by
      have hMul : 0 ≤ frobNormSq Y * (frobNormSq X - 2 * t * ((X * Yᴴ).trace).re + t ^ 2 * frobNormSq Y) :=
        mul_nonneg hYpos.le hNonneg
      have hSimpl : frobNormSq Y * (frobNormSq X - 2 * t * ((X * Yᴴ).trace).re + t ^ 2 * frobNormSq Y) =
          frobNormSq X * frobNormSq Y - ((X * Yᴴ).trace).re ^ 2 := by
        simp only [t]; field_simp [hYpos.ne']; ring
      linarith
    have hProd : (frobNorm X * frobNorm Y) ^ 2 = frobNormSq X * frobNormSq Y := by
      rw [mul_pow, frobNorm_sq, frobNorm_sq]
    have hNonnegP : 0 ≤ frobNorm X * frobNorm Y := mul_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y)
    nlinarith

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNorm_add_le (X Y : QMat) : frobNorm (X + Y) ≤ frobNorm X + frobNorm Y := by
  have hYX_re : ((Y * Xᴴ).trace).re = ((X * Yᴴ).trace).re := by
    have hAdj : (X * Yᴴ)ᴴ = Y * Xᴴ := by simp [Matrix.conjTranspose_mul]
    have hTr : (Y * Xᴴ).trace = star (X * Yᴴ).trace := by
      rw [← hAdj, Matrix.trace_conjTranspose]
    rw [hTr, Complex.star_def, Complex.conj_re]
  have hSq : frobNormSq (X + Y) ≤ (frobNorm X + frobNorm Y) ^ 2 := by
    rw [frobNormSq_eq_trace_re, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add]
    simp only [Complex.add_re, ← frobNormSq_eq_trace_re, hYX_re]
    have hCS := frob_inner_re_le X Y
    have h1 := frobNorm_sq X
    have h2 := frobNorm_sq Y
    nlinarith
  have hNN : 0 ≤ frobNorm X + frobNorm Y := add_nonneg (frobNorm_nonneg X) (frobNorm_nonneg Y)
  rw [frobNorm]
  exact Real.sqrt_le_iff.mpr ⟨hNN, hSq⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma frobNorm_sum_le {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → QMat) :
    frobNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, frobNorm (f i) := by
  induction s using Finset.induction with
  | empty => simp [frobNorm, frobNormSq]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (frobNorm_add_le _ _).trans (add_le_add le_rfl ih)

private structure GateCNeSetup (ctx : QuantumContext B) (H : BusMat B) (g : SiteGate B) where
  U₀ : QMat
  U₁ : QMat
  c_norm : ℝ
  a : BusLabel B → ℂ
  W_act : BusMat B
  W_g : BusMat B
  U_inact : BusLabel B → QMat
  p₀ : ℝ
  p₁ : ℝ
  hc_pos : 0 < c_norm
  hp₀_pos : 0 < p₀
  hp₁_pos : 0 < p₁
  hU₀L : U₀ᴴ * U₀ = 1
  hU₀R : U₀ * U₀ᴴ = 1
  hU₁L : U₁ᴴ * U₁ = 1
  hU₁R : U₁ * U₁ᴴ = 1
  hWactL : W_actᴴ * W_act = 1
  hWactR : W_act * W_actᴴ = 1
  hWgL : W_gᴴ * W_g = 1
  hWgR : W_g * W_gᴴ = 1
  hUinact : ∀ k, ¬ IsActive H k → (U_inact k)ᴴ * U_inact k = 1 ∧ U_inact k * (U_inact k)ᴴ = 1
  hWact_def : ∀ i j, W_act i j =
    if IsActive H i ∧ IsActive H j then
      ((c_norm : ℝ) : ℂ) * (if i = j then a i else H i j)
    else if i = j then 1 else 0
  hImConst : ∀ i j, H i j ≠ 0 → (a i).im = (a j).im
  hg_fac : g = ((1 : QMat) ⊗ₖ W_g) * gateHat H U₀ U₁ W_act U_inact
  hg_act : ∀ (a_q p : Qubit) (r i : BusLabel B), IsActive H i →
    g (a_q, r) (p, i) =
      (if IsActive H i then W_g r i else 0) * U₀ a_q 0 * star (U₁ p 0) +
      (if IsActive H i then ∑ k : BusLabel B, (if IsActive H k then W_g r k else 0) * W_act k i else 0) *
        U₀ a_q 1 * star (U₁ p 1)
  hM_act : ∀ (r j i : BusLabel B), IsActive H j → IsActive H i →
    compressedEffect ctx.ω.matrix (localLiftA g) r j i =
      ((p₀ : ℝ) : ℂ) * star (if IsActive H j then W_g r j else 0) * (if IsActive H i then W_g r i else 0) +
      ((p₁ : ℝ) : ℂ) *
        star (if IsActive H j then ∑ k : BusLabel B, (if IsActive H k then W_g r k else 0) * W_act k j else 0) *
        (if IsActive H i then ∑ k : BusLabel B, (if IsActive H k then W_g r k else 0) * W_act k i else 0)

private lemma exists_gateCNeSetup (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hCne : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0) :
    Nonempty (GateCNeSetup ctx H g) := by
  obtain ⟨U₀, U₁, c_norm, a, W_act, W_g, U_inact, hc_pos, hU₀L, hU₀R, hU₁L, hU₁R,
    hWactL, hWactR, hWgL, hWgR, hUinact, hWact_def, hImConst, hg_fac⟩ :=
    singleGate_normalForm_C_ne_zero ctx hFull H hH hd hne hKern g hg hCne
  let v₀ : Qubit → ℂ := fun p => U₁ p 0
  let v₁ : Qubit → ℂ := fun p => U₁ p 1
  have hv₀_ne : v₀ ≠ 0 := fun h0 => by
    have h1' := congrFun (congrFun hU₁L 0) 0
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, show ∀ p, U₁ p 0 = 0 from congrFun h0] at h1'
  have hv₁_ne : v₁ ≠ 0 := fun h0 => by
    have h1' := congrFun (congrFun hU₁L 1) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, show ∀ p, U₁ p 1 = 0 from congrFun h0] at h1'
  have hPos0 := omega_marginalA_pos ctx.ω.positive hFull v₀ hv₀_ne
  have hPos1 := omega_marginalA_pos ctx.ω.positive hFull v₁ hv₁_ne
  have hMargH : (marginalA ctx.ω.matrix).IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, marginalA, star_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun ctx.ω.positive.isHermitian.eq (p, b)) (q, b)
  have hQuadReal : ∀ v : Qubit → ℂ, (∑ p : Qubit, ∑ q : Qubit, star (v p) * marginalA ctx.ω.matrix p q * v q).im = 0 := by
    intro v
    have hSt : star (∑ p : Qubit, ∑ q : Qubit, star (v p) * marginalA ctx.ω.matrix p q * v q) =
        ∑ p : Qubit, ∑ q : Qubit, star (v p) * marginalA ctx.ω.matrix p q * v q := by
      simp only [star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      have hHpq : star (marginalA ctx.ω.matrix q p) = marginalA ctx.ω.matrix p q := by
        simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hMargH.eq p) q
      rw [hHpq]; ring
    have hIm := congrArg Complex.im hSt
    simp only [Complex.star_def, Complex.conj_im] at hIm ⊢
    linarith
  let p₀ : ℝ := (∑ p : Qubit, ∑ q : Qubit, star (v₀ p) * marginalA ctx.ω.matrix p q * v₀ q).re
  let p₁ : ℝ := (∑ p : Qubit, ∑ q : Qubit, star (v₁ p) * marginalA ctx.ω.matrix p q * v₁ q).re
  have hp₀_pos : 0 < p₀ := by
    have hEq : star v₀ ⬝ᵥ marginalA ctx.ω.matrix *ᵥ v₀ =
        ∑ p : Qubit, ∑ q : Qubit, star (v₀ p) * marginalA ctx.ω.matrix p q * v₀ q := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simpa [p₀, hEq] using hPos0
  have hp₁_pos : 0 < p₁ := by
    have hEq : star v₁ ⬝ᵥ marginalA ctx.ω.matrix *ᵥ v₁ =
        ∑ p : Qubit, ∑ q : Qubit, star (v₁ p) * marginalA ctx.ω.matrix p q * v₁ q := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    simpa [p₁, hEq] using hPos1
  have hp₀_eq : ((p₀ : ℝ) : ℂ) = ∑ p : Qubit, ∑ q : Qubit, star (U₁ p 0) * marginalA ctx.ω.matrix p q * U₁ q 0 := by
    apply Complex.ext
    · simp [p₀, v₀]
    · simp only [Complex.ofReal_im]; exact (hQuadReal v₀).symm
  have hp₁_eq : ((p₁ : ℝ) : ℂ) = ∑ p : Qubit, ∑ q : Qubit, star (U₁ p 1) * marginalA ctx.ω.matrix p q * U₁ q 1 := by
    apply Complex.ext
    · simp [p₁, v₁]
    · simp only [Complex.ofReal_im]; exact (hQuadReal v₁).symm
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * W_act k i else 0
  have hg_act : ∀ (a_q p : Qubit) (r i : BusLabel B), IsActive H i →
      g (a_q, r) (p, i) = u_vec r i * U₀ a_q 0 * star (U₁ p 0) + v_vec r i * U₀ a_q 1 * star (U₁ p 1) := by
    intro a_q p r i hi
    rw [hg_fac]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    rw [Finset.sum_eq_single a_q]
    · simp only [↓reduceIte, one_mul, gateHat, hi, and_true, u_vec, v_vec]
      have hSplit : ∀ k : BusLabel B,
          W_g r k * (if IsActive H k then
            (if k = i then U₀ a_q 0 * star (U₁ p 0) else 0) + U₀ a_q 1 * star (U₁ p 1) * W_act k i
          else if ¬IsActive H k ∧ k = i then U_inact k a_q p else 0) =
          (if k = i then W_g r i * U₀ a_q 0 * star (U₁ p 0) else 0) +
          (if IsActive H k then W_g r k * W_act k i else 0) * (U₀ a_q 1 * star (U₁ p 1)) := by
        intro k
        by_cases hk : IsActive H k
        · by_cases hki : k = i
          · subst hki; simp [hk]; ring
          · simp [hk, hki]; ring
        · have hki : k ≠ i := fun h => hk (h ▸ hi)
          simp [hk, hki]
      simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.sum_mul]
      have h1' : (∑ k : BusLabel B, if k = i then W_g r i * U₀ a_q 0 * star (U₁ p 0) else 0) =
          W_g r i * U₀ a_q 0 * star (U₁ p 0) := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      rw [h1']
      have h2' : (∑ k : BusLabel B, if IsActive H k then W_g r k * W_act k i else 0) =
          ∑ k : BusLabel B, (if IsActive H k then W_g r k else 0) * W_act k i := by
        refine Finset.sum_congr rfl fun k _ => by by_cases hk : IsActive H k <;> simp [hk]
      rw [h2']; ring
    · intro b _ hba; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hba]
    · intro hm; exact (hm (Finset.mem_univ a_q)).elim
  have hM_act : ∀ (r j i : BusLabel B), IsActive H j → IsActive H i →
      compressedEffect ctx.ω.matrix (localLiftA g) r j i =
        ((p₀ : ℝ) : ℂ) * star (u_vec r j) * u_vec r i + ((p₁ : ℝ) : ℂ) * star (v_vec r j) * v_vec r i := by
    intro r j i hj hi
    simp only [compressedEffect_localLiftA_apply, hg_act _ _ r j hj, hg_act _ _ r i hi,
      star_add, star_mul, star_star]
    have hU00 : ∑ a_q : Qubit, star (U₀ a_q 0) * U₀ a_q 0 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₀L 0) 0
    have hU01 : ∑ a_q : Qubit, star (U₀ a_q 0) * U₀ a_q 1 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₀L 0) 1
    have hU10 : ∑ a_q : Qubit, star (U₀ a_q 1) * U₀ a_q 0 = 0 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₀L 1) 0
    have hU11 : ∑ a_q : Qubit, star (U₀ a_q 1) * U₀ a_q 1 = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₀L 1) 1
    have hSwap : (∑ a_q : Qubit, ∑ p : Qubit, ∑ q : Qubit,
        marginalA ctx.ω.matrix p q *
          (U₁ q 0 * (star (U₀ a_q 0) * star (u_vec r j)) + U₁ q 1 * (star (U₀ a_q 1) * star (v_vec r j))) *
          (u_vec r i * U₀ a_q 0 * star (U₁ p 0) + v_vec r i * U₀ a_q 1 * star (U₁ p 1))) =
        ∑ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q *
          (star (U₁ p 0) * U₁ q 0 * (star (u_vec r j) * u_vec r i) +
           star (U₁ p 1) * U₁ q 1 * (star (v_vec r j) * v_vec r i)) := by
      trans ∑ p : Qubit, ∑ q : Qubit, ∑ a_q : Qubit,
          marginalA ctx.ω.matrix p q *
            (U₁ q 0 * (star (U₀ a_q 0) * star (u_vec r j)) + U₁ q 1 * (star (U₀ a_q 1) * star (v_vec r j))) *
            (u_vec r i * U₀ a_q 0 * star (U₁ p 0) + v_vec r i * U₀ a_q 1 * star (U₁ p 1))
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
      · refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
        have hExp : ∀ a_q : Qubit,
            marginalA ctx.ω.matrix p q *
              (U₁ q 0 * (star (U₀ a_q 0) * star (u_vec r j)) + U₁ q 1 * (star (U₀ a_q 1) * star (v_vec r j))) *
              (u_vec r i * U₀ a_q 0 * star (U₁ p 0) + v_vec r i * U₀ a_q 1 * star (U₁ p 1)) =
            (marginalA ctx.ω.matrix p q * star (U₁ p 0) * U₁ q 0 * (star (u_vec r j) * u_vec r i)) * (star (U₀ a_q 0) * U₀ a_q 0) +
            (marginalA ctx.ω.matrix p q * star (U₁ p 1) * U₁ q 0 * (star (u_vec r j) * v_vec r i)) * (star (U₀ a_q 0) * U₀ a_q 1) +
            (marginalA ctx.ω.matrix p q * star (U₁ p 0) * U₁ q 1 * (star (v_vec r j) * u_vec r i)) * (star (U₀ a_q 1) * U₀ a_q 0) +
            (marginalA ctx.ω.matrix p q * star (U₁ p 1) * U₁ q 1 * (star (v_vec r j) * v_vec r i)) * (star (U₀ a_q 1) * U₀ a_q 1) := by
          intro a_q; ring
        simp_rw [hExp, Finset.sum_add_distrib, ← Finset.mul_sum, hU00, hU01, hU10, hU11]
        ring
    rw [hSwap, hp₀_eq, hp₁_eq]
    simp only [Finset.sum_mul]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  exact ⟨⟨U₀, U₁, c_norm, a, W_act, W_g, U_inact, p₀, p₁, hc_pos, hp₀_pos, hp₁_pos,
    hU₀L, hU₀R, hU₁L, hU₁R, hWactL, hWactR, hWgL, hWgR, hUinact, hWact_def, hImConst, hg_fac,
    hg_act, hM_act⟩⟩

private lemma popA_diag_step1_deg1 (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hNotSE : ¬ IsSingleEdge H)
    (g : SiteGate B) (D : GateCNeSetup ctx H g)
    (d_coeff : BusLabel B → BusLabel B → ℂ) (γ : BusLabel B → ℝ)
    (hM_decomp : ∀ r, compressedEffect ctx.ω.matrix (localLiftA g) r = Matrix.diagonal (d_coeff r) + ((γ r : ℝ) : ℂ) • H)
    (r_pos : BusLabel B) (hγ_pos : 0 < γ r_pos)
    (hDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z) : False := by
  obtain ⟨_, _, c_norm, a, W_act, W_g, _, p₀, p₁, hc_pos, hp₀_pos, hp₁_pos,
    _, _, _, _, _, hWactR, _, _, _, hWact_def, _, _, _, hM_act⟩ := D
  have hc_ne : ((c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * W_act k i else 0
  have hAdj_symm : ∀ x y, H x y ≠ 0 → H y x ≠ 0 := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    rw [hS]; exact star_ne_zero.mpr hxy
  obtain ⟨x₁, y₁, hH1⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra h; push_neg at h; apply hne; ext i j; exact h i j
  have hxy1 : x₁ ≠ y₁ := by rintro rfl; exact hH1 (hd x₁)
  obtain ⟨x₂, y₂, hH2, hNot1⟩ := not_singleEdge_exists_third_active_edge H hd hNotSE hH1
  have hxy2 : x₂ ≠ y₂ := by rintro rfl; exact hH2 (hd x₂)
  have hDisj : x₂ ≠ x₁ ∧ x₂ ≠ y₁ ∧ y₂ ≠ x₁ ∧ y₂ ≠ y₁ := by
    have hH1' : H y₁ x₁ ≠ 0 := hAdj_symm x₁ y₁ hH1
    have hH2' : H y₂ x₂ ≠ 0 := hAdj_symm x₂ y₂ hH2
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hNot1 (Or.inl ⟨rfl, hDeg1 x₂ y₂ y₁ hH2 hH1⟩)
    · rintro rfl; exact hNot1 (Or.inr ⟨rfl, hDeg1 x₂ y₂ x₁ hH2 hH1'⟩)
    · rintro rfl; exact hNot1 (Or.inr ⟨hDeg1 y₂ x₂ y₁ hH2' hH1, rfl⟩)
    · rintro rfl; exact hNot1 (Or.inl ⟨hDeg1 y₂ x₂ x₁ hH2' hH1', rfl⟩)
  have hx₁Act : IsActive H x₁ := ⟨y₁, hH1⟩
  have hy₁Act : IsActive H y₁ := ⟨x₁, hAdj_symm x₁ y₁ hH1⟩
  have hx₂Act : IsActive H x₂ := ⟨y₂, hH2⟩
  have hy₂Act : IsActive H y₂ := ⟨x₂, hAdj_symm x₂ y₂ hH2⟩
  have hNoEdge : ∀ s t : BusLabel B, (s = x₁ ∨ s = y₁) → (t = x₂ ∨ t = y₂) → H s t = 0 := by
    intro s t hs ht
    by_contra hne0
    rcases hs with hs | hs <;> rcases ht with ht | ht <;> rw [hs, ht] at hne0
    · exact hDisj.2.1 (hDeg1 x₁ x₂ y₁ hne0 hH1)
    · exact hDisj.2.2.2 (hDeg1 x₁ y₂ y₁ hne0 hH1)
    · exact hDisj.1 (hDeg1 y₁ x₂ x₁ hne0 (hAdj_symm x₁ y₁ hH1))
    · exact hDisj.2.2.1 (hDeg1 y₁ y₂ x₁ hne0 (hAdj_symm x₁ y₁ hH1))
  have hSumRe0 : ∀ x y : BusLabel B, H x y ≠ 0 → (a x).re + (a y).re = 0 := by
    intro x y hHxy
    have hxy : x ≠ y := by rintro rfl; exact hHxy (hd x)
    have hxA : IsActive H x := ⟨y, hHxy⟩
    have hyA : IsActive H y := ⟨x, hAdj_symm x y hHxy⟩
    have hW0 := congrFun (congrFun hWactR x) y
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hxy, ↓reduceIte] at hW0
    have hOnly2 : ∑ k : BusLabel B, W_act x k * star (W_act y k) =
        W_act x x * star (W_act y x) + W_act x y * star (W_act y y) := by
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair hxy]
      · intro k _ hk
        have hkx : k ≠ x := fun h => hk (by simp [h])
        have hky : k ≠ y := fun h => hk (by simp [h])
        have hHxk : H x k = 0 := by by_contra h0; exact hky (hDeg1 x k y h0 hHxy)
        rw [hWact_def x k]
        by_cases hkA : IsActive H k
        · simp [hxA, hkA, hkx.symm, hHxk]
        · simp [hxA, hkA, hkx.symm]
    rw [hOnly2, hWact_def x x, hWact_def y x, hWact_def x y, hWact_def y y] at hW0
    simp only [hxA, hyA, and_self, ↓reduceIte, hxy, Ne.symm hxy, star_mul, Complex.star_def,
      Complex.conj_ofReal] at hW0
    have hHyx_s : (starRingEnd ℂ) (H y x) = H x y := by
      simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq x) y
    rw [hHyx_s] at hW0
    have hFac : (((c_norm : ℝ) : ℂ) * ((c_norm : ℝ) : ℂ) * H x y) * (a x + (starRingEnd ℂ) (a y)) = 0 := by
      linear_combination hW0
    have hA0 := (mul_eq_zero.mp hFac).resolve_left (mul_ne_zero (mul_ne_zero hc_ne hc_ne) hHxy)
    have hRe := congrArg Complex.re hA0
    simpa [Complex.add_re, Complex.conj_re] using hRe
  have hM_edge : ∀ x y : BusLabel B, H x y ≠ 0 → IsActive H x → IsActive H y →
      ((p₀ : ℝ) : ℂ) * star (u_vec r_pos x) * u_vec r_pos y +
      ((p₁ : ℝ) : ℂ) * star (v_vec r_pos x) * v_vec r_pos y = ((γ r_pos : ℝ) : ℂ) * H x y := by
    intro x y hHxy hxA hyA
    have hxy : x ≠ y := by rintro rfl; exact hHxy (hd x)
    have h1 := congrFun (congrFun (hM_decomp r_pos) x) y
    rw [hM_act r_pos x y hxA hyA] at h1
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hxy, ↓reduceIte, zero_add,
      Matrix.smul_apply, smul_eq_mul] at h1
    exact h1
  have hM_cross : ∀ s t : BusLabel B, (s = x₁ ∨ s = y₁) → (t = x₂ ∨ t = y₂) →
      ((p₀ : ℝ) : ℂ) * star (u_vec r_pos s) * u_vec r_pos t +
      ((p₁ : ℝ) : ℂ) * star (v_vec r_pos s) * v_vec r_pos t = 0 := by
    intro s t hs ht
    have hsA : IsActive H s := by rcases hs with rfl | rfl <;> assumption
    have htA : IsActive H t := by rcases ht with rfl | rfl <;> assumption
    have hst : s ≠ t := by
      rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
      · exact hDisj.1.symm
      · exact hDisj.2.2.1.symm
      · exact hDisj.2.1.symm
      · exact hDisj.2.2.2.symm
    have h1 := congrFun (congrFun (hM_decomp r_pos) s) t
    rw [hM_act r_pos s t hsA htA] at h1
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hst, ↓reduceIte, zero_add,
      Matrix.smul_apply, smul_eq_mul, hNoEdge s t hs ht, mul_zero] at h1
    exact h1
  have hγ_pos_c : ((γ r_pos : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hγ_pos.ne'
  have hNZ_pt : ∀ s t : BusLabel B, H s t ≠ 0 → IsActive H s → IsActive H t →
      u_vec r_pos s ≠ 0 ∨ v_vec r_pos s ≠ 0 := by
    intro s t hHst hsA htA
    by_contra h; push_neg at h
    have h1 := hM_edge s t hHst hsA htA
    rw [h.1, h.2] at h1; simp at h1
    rcases h1 with hγ0 | hH0
    · exact hγ_pos.ne' hγ0
    · exact hHst hH0
  have hp0c : ((p₀ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp₀_pos.ne'
  have hp1c : ((p₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hp₁_pos.ne'
  have hCol1 : u_vec r_pos x₁ * v_vec r_pos y₁ = u_vec r_pos y₁ * v_vec r_pos x₁ := by
    have h1 := hM_cross x₁ x₂ (Or.inl rfl) (Or.inl rfl)
    have h2 := hM_cross y₁ x₂ (Or.inr rfl) (Or.inl rfl)
    rcases hNZ_pt x₂ y₂ hH2 hx₂Act hy₂Act with hu | hv
    · have hS1 := congrArg star h1
      have hS2 := congrArg star h2
      simp only [star_add, star_mul, star_zero, Complex.star_def, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply] at hS1 hS2
      have hMul : ((p₀ : ℝ) : ℂ) * (starRingEnd ℂ) (u_vec r_pos x₂) *
          (u_vec r_pos x₁ * v_vec r_pos y₁ - u_vec r_pos y₁ * v_vec r_pos x₁) = 0 := by
        linear_combination v_vec r_pos y₁ * hS1 - v_vec r_pos x₁ * hS2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hp0c (star_ne_zero.mpr hu)))
    · have hS1 := congrArg star h1
      have hS2 := congrArg star h2
      simp only [star_add, star_mul, star_zero, Complex.star_def, Complex.conj_ofReal,
        RingHomCompTriple.comp_apply, RingHom.id_apply] at hS1 hS2
      have hMul : ((p₁ : ℝ) : ℂ) * (starRingEnd ℂ) (v_vec r_pos x₂) *
          (u_vec r_pos x₁ * v_vec r_pos y₁ - u_vec r_pos y₁ * v_vec r_pos x₁) = 0 := by
        linear_combination u_vec r_pos x₁ * hS2 - u_vec r_pos y₁ * hS1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hp1c (star_ne_zero.mpr hv)))
  have hCol2 : u_vec r_pos x₂ * v_vec r_pos y₂ = u_vec r_pos y₂ * v_vec r_pos x₂ := by
    have h1 := hM_cross x₁ x₂ (Or.inl rfl) (Or.inl rfl)
    have h2 := hM_cross x₁ y₂ (Or.inl rfl) (Or.inr rfl)
    rcases hNZ_pt x₁ y₁ hH1 hx₁Act hy₁Act with hu | hv
    · have hMul : ((p₀ : ℝ) : ℂ) * star (u_vec r_pos x₁) *
          (u_vec r_pos x₂ * v_vec r_pos y₂ - u_vec r_pos y₂ * v_vec r_pos x₂) = 0 := by
        linear_combination v_vec r_pos y₂ * h1 - v_vec r_pos x₂ * h2
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hp0c (star_ne_zero.mpr hu)))
    · have hMul : ((p₁ : ℝ) : ℂ) * star (v_vec r_pos x₁) *
          (u_vec r_pos x₂ * v_vec r_pos y₂ - u_vec r_pos y₂ * v_vec r_pos x₂) = 0 := by
        linear_combination u_vec r_pos x₂ * h2 - u_vec r_pos y₂ * h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left (mul_ne_zero hp1c (star_ne_zero.mpr hv)))
  have hBlockEig : ∀ x y : BusLabel B, H x y ≠ 0 → IsActive H x → IsActive H y →
      u_vec r_pos x * v_vec r_pos y = u_vec r_pos y * v_vec r_pos x →
      ∃ μ : ℂ, u_vec r_pos x ≠ 0 ∧ u_vec r_pos y ≠ 0 ∧
        v_vec r_pos x = μ * u_vec r_pos x ∧ v_vec r_pos y = μ * u_vec r_pos y ∧
        star μ * μ = 1 ∧ 0 < μ.re := by
    intro x y hHxy hxA hyA hCol
    have hxy : x ≠ y := by rintro rfl; exact hHxy (hd x)
    have hv_form : ∀ s : BusLabel B, s = x ∨ s = y →
        v_vec r_pos s = u_vec r_pos x * W_act x s + u_vec r_pos y * W_act y s := by
      intro s hs
      have hsA : IsActive H s := by rcases hs with rfl | rfl <;> assumption
      simp only [v_vec, hsA, ↓reduceIte]
      rw [← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair hxy]
      · intro k _ hk
        have hkx : k ≠ x := fun h => hk (by simp [h])
        have hky : k ≠ y := fun h => hk (by simp [h])
        have hHks : H k s = 0 := by
          by_contra h0
          have hHsk : H s k ≠ 0 := hAdj_symm k s h0
          rcases hs with hs | hs <;> rw [hs] at hHsk
          · exact hky (hDeg1 x k y hHsk hHxy)
          · exact hkx (hDeg1 y k x hHsk (hAdj_symm x y hHxy))
        have hks : k ≠ s := by rcases hs with rfl | rfl <;> assumption
        rw [hWact_def k s]
        by_cases hkA : IsActive H k
        · simp [hkA, hsA, hks, hHks]
        · simp [hkA, hsA, hks]
    have hu_or : u_vec r_pos x ≠ 0 ∨ u_vec r_pos y ≠ 0 := by
      by_contra h; push_neg at h
      have hvx0 : v_vec r_pos x = 0 := by rw [hv_form x (Or.inl rfl), h.1, h.2]; ring
      rcases hNZ_pt x y hHxy hxA hyA with hux | hvx
      · exact hux h.1
      · exact hvx hvx0
    have hExμ : ∃ μ : ℂ, v_vec r_pos x = μ * u_vec r_pos x ∧ v_vec r_pos y = μ * u_vec r_pos y := by
      rcases hu_or with hux | huy
      · refine ⟨v_vec r_pos x / u_vec r_pos x, by rw [div_mul_cancel₀ _ hux], ?_⟩
        have h1 : u_vec r_pos x * (v_vec r_pos y - (v_vec r_pos x / u_vec r_pos x) * u_vec r_pos y) = 0 := by
          calc u_vec r_pos x * (v_vec r_pos y - (v_vec r_pos x / u_vec r_pos x) * u_vec r_pos y)
              = u_vec r_pos x * v_vec r_pos y - (u_vec r_pos x * (v_vec r_pos x / u_vec r_pos x)) * u_vec r_pos y := by ring
            _ = u_vec r_pos x * v_vec r_pos y - v_vec r_pos x * u_vec r_pos y := by rw [mul_div_cancel₀ _ hux]
            _ = 0 := by linear_combination hCol
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hux)
      · refine ⟨v_vec r_pos y / u_vec r_pos y, ?_, by rw [div_mul_cancel₀ _ huy]⟩
        have h1 : u_vec r_pos y * (v_vec r_pos x - (v_vec r_pos y / u_vec r_pos y) * u_vec r_pos x) = 0 := by
          calc u_vec r_pos y * (v_vec r_pos x - (v_vec r_pos y / u_vec r_pos y) * u_vec r_pos x)
              = u_vec r_pos y * v_vec r_pos x - (u_vec r_pos y * (v_vec r_pos y / u_vec r_pos y)) * u_vec r_pos x := by ring
            _ = u_vec r_pos y * v_vec r_pos x - v_vec r_pos y * u_vec r_pos x := by rw [mul_div_cancel₀ _ huy]
            _ = 0 := by linear_combination -hCol
        exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left huy)
    obtain ⟨μ, hvx_eq, hvy_eq⟩ := hExμ
    have hNormEq : Complex.normSq (v_vec r_pos x) + Complex.normSq (v_vec r_pos y) =
        Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y) := by
      have hC : star (v_vec r_pos x) * v_vec r_pos x + star (v_vec r_pos y) * v_vec r_pos y =
          star (u_vec r_pos x) * u_vec r_pos x + star (u_vec r_pos y) * u_vec r_pos y := by
        rw [hv_form x (Or.inl rfl), hv_form y (Or.inr rfl)]
        have hWxx := congrFun (congrFun hWactR x) x
        have hWyy := congrFun (congrFun hWactR y) y
        have hWxy := congrFun (congrFun hWactR x) y
        have hWyx := congrFun (congrFun hWactR y) x
        have hSum2 : ∀ s t : BusLabel B, (s = x ∨ s = y) → (t = x ∨ t = y) →
            (W_act * W_actᴴ) s t = W_act s x * star (W_act t x) + W_act s y * star (W_act t y) := by
          intro s t hs ht
          rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ ({x, y} : Finset (BusLabel B)))]
          · simp [Finset.sum_pair hxy, Matrix.conjTranspose_apply]
          · intro k _ hk
            have hkx : k ≠ x := fun h => hk (by simp [h])
            have hky : k ≠ y := fun h => hk (by simp [h])
            have hks : s ≠ k := by rcases hs with rfl | rfl <;> exact Ne.symm ‹_›
            have hHsk : H s k = 0 := by
              by_contra h0
              rcases hs with hs | hs <;> rw [hs] at h0
              · exact hky (hDeg1 x k y h0 hHxy)
              · exact hkx (hDeg1 y k x h0 (hAdj_symm x y hHxy))
            have hsA : IsActive H s := by rcases hs with rfl | rfl <;> assumption
            rw [hWact_def s k]
            by_cases hkA : IsActive H k
            · simp [hsA, hkA, hks, hHsk]
            · simp [hsA, hkA, hks]
        rw [hSum2 x x (Or.inl rfl) (Or.inl rfl)] at hWxx
        rw [hSum2 y y (Or.inr rfl) (Or.inr rfl)] at hWyy
        rw [hSum2 x y (Or.inl rfl) (Or.inr rfl)] at hWxy
        rw [hSum2 y x (Or.inr rfl) (Or.inl rfl)] at hWyx
        simp only [Matrix.one_apply, ↓reduceIte, hxy, Ne.symm hxy] at hWxx hWyy hWxy hWyx
        simp only [star_add, star_mul]
        linear_combination
          (star (u_vec r_pos x) * u_vec r_pos x) * hWxx +
          (star (u_vec r_pos y) * u_vec r_pos y) * hWyy +
          (star (u_vec r_pos y) * u_vec r_pos x) * hWxy +
          (star (u_vec r_pos x) * u_vec r_pos y) * hWyx
      have hRe := congrArg Complex.re hC
      have hN : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.add_re, hN] using hRe
    have hμ_unit : star μ * μ = 1 := by
      have h1 : Complex.normSq μ * (Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y)) =
          1 * (Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y)) := by
        calc Complex.normSq μ * (Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y))
            = Complex.normSq (μ * u_vec r_pos x) + Complex.normSq (μ * u_vec r_pos y) := by
                rw [map_mul, map_mul]; ring
          _ = Complex.normSq (v_vec r_pos x) + Complex.normSq (v_vec r_pos y) := by
                rw [← hvx_eq, ← hvy_eq]
          _ = 1 * (Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y)) := by
                rw [hNormEq, one_mul]
      have hPosU : 0 < Complex.normSq (u_vec r_pos x) + Complex.normSq (u_vec r_pos y) := by
        rcases hu_or with hux | huy
        · linarith [Complex.normSq_pos.mpr hux, Complex.normSq_nonneg (u_vec r_pos y)]
        · linarith [Complex.normSq_nonneg (u_vec r_pos x), Complex.normSq_pos.mpr huy]
      have hns1 : Complex.normSq μ = 1 := mul_right_cancel₀ hPosU.ne' h1
      rw [Complex.star_def, mul_comm, Complex.mul_conj, hns1]; simp
    have hEdgeU : ((p₀ + p₁ : ℝ) : ℂ) * (star (u_vec r_pos x) * u_vec r_pos y) =
        ((γ r_pos : ℝ) : ℂ) * H x y := by
      have h1 := hM_edge x y hHxy hxA hyA
      rw [hvx_eq, hvy_eq, star_mul] at h1
      calc ((p₀ + p₁ : ℝ) : ℂ) * (star (u_vec r_pos x) * u_vec r_pos y)
          = ((p₀ : ℝ) : ℂ) * star (u_vec r_pos x) * u_vec r_pos y +
            ((p₁ : ℝ) : ℂ) * (star μ * μ) * star (u_vec r_pos x) * u_vec r_pos y := by
              rw [hμ_unit, Complex.ofReal_add]; ring
        _ = ((γ r_pos : ℝ) : ℂ) * H x y := by linear_combination h1
    have hux_ne : u_vec r_pos x ≠ 0 := fun h0 => by
      rw [h0, star_zero, zero_mul, mul_zero] at hEdgeU
      exact mul_ne_zero hγ_pos_c hHxy hEdgeU.symm
    have huy_ne : u_vec r_pos y ≠ 0 := fun h0 => by
      rw [h0, mul_zero, mul_zero] at hEdgeU
      exact mul_ne_zero hγ_pos_c hHxy hEdgeU.symm
    have hEqX := hvx_eq.symm.trans (hv_form x (Or.inl rfl))
    have hEqY := hvy_eq.symm.trans (hv_form y (Or.inr rfl))
    rw [hWact_def x x, hWact_def y x] at hEqX
    rw [hWact_def x y, hWact_def y y] at hEqY
    simp only [hxA, hyA, and_self, ↓reduceIte, hxy, Ne.symm hxy] at hEqX hEqY
    have hHyx_s : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    rw [hHyx_s] at hEqX
    have hPsum_pos : 0 < p₀ + p₁ := add_pos hp₀_pos hp₁_pos
    have hPsum_ne : ((p₀ + p₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hPsum_pos.ne'
    have hStepX : (μ - ((c_norm : ℝ) : ℂ) * a x) * ((Complex.normSq (u_vec r_pos x) : ℝ) : ℂ) =
        ((c_norm * Complex.normSq (H x y) * γ r_pos / (p₀ + p₁) : ℝ) : ℂ) := by
      have h1 : (μ - ((c_norm : ℝ) : ℂ) * a x) * u_vec r_pos x =
          ((c_norm : ℝ) : ℂ) * u_vec r_pos y * star (H x y) := by linear_combination hEqX
      have h2 : (μ - ((c_norm : ℝ) : ℂ) * a x) * (star (u_vec r_pos x) * u_vec r_pos x) * H x y =
          ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * (star (u_vec r_pos x) * u_vec r_pos y) := by
        calc (μ - ((c_norm : ℝ) : ℂ) * a x) * (star (u_vec r_pos x) * u_vec r_pos x) * H x y
            = star (u_vec r_pos x) * ((μ - ((c_norm : ℝ) : ℂ) * a x) * u_vec r_pos x) * H x y := by ring
          _ = star (u_vec r_pos x) * (((c_norm : ℝ) : ℂ) * u_vec r_pos y * star (H x y)) * H x y := by rw [h1]
          _ = _ := by ring
      have h3 : ((p₀ + p₁ : ℝ) : ℂ) * ((μ - ((c_norm : ℝ) : ℂ) * a x) * (star (u_vec r_pos x) * u_vec r_pos x)) * H x y =
          ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * ((γ r_pos : ℝ) : ℂ) * H x y := by
        calc _ = ((p₀ + p₁ : ℝ) : ℂ) * ((μ - ((c_norm : ℝ) : ℂ) * a x) * (star (u_vec r_pos x) * u_vec r_pos x) * H x y) := by ring
          _ = ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * (((p₀ + p₁ : ℝ) : ℂ) * (star (u_vec r_pos x) * u_vec r_pos y)) := by rw [h2]; ring
          _ = _ := by rw [hEdgeU]; ring
      have h4 := mul_right_cancel₀ hHxy h3
      have hns_u : star (u_vec r_pos x) * u_vec r_pos x = ((Complex.normSq (u_vec r_pos x) : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hns_H : H x y * star (H x y) = ((Complex.normSq (H x y) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hns_u, hns_H] at h4
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, eq_div_iff hPsum_ne]
      linear_combination h4
    have hStepY : (μ - ((c_norm : ℝ) : ℂ) * a y) * ((Complex.normSq (u_vec r_pos y) : ℝ) : ℂ) =
        ((c_norm * Complex.normSq (H x y) * γ r_pos / (p₀ + p₁) : ℝ) : ℂ) := by
      have hEdgeU_s : ((p₀ + p₁ : ℝ) : ℂ) * (u_vec r_pos x * star (u_vec r_pos y)) =
          ((γ r_pos : ℝ) : ℂ) * star (H x y) := by
        have hs := congrArg star hEdgeU
        simp only [star_mul, Complex.star_def, Complex.conj_ofReal,
          RingHomCompTriple.comp_apply, RingHom.id_apply] at hs
        simp only [Complex.star_def]
        linear_combination hs
      have h1 : (μ - ((c_norm : ℝ) : ℂ) * a y) * u_vec r_pos y =
          ((c_norm : ℝ) : ℂ) * u_vec r_pos x * H x y := by linear_combination hEqY
      have h2 : (μ - ((c_norm : ℝ) : ℂ) * a y) * (star (u_vec r_pos y) * u_vec r_pos y) * star (H x y) =
          ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * (u_vec r_pos x * star (u_vec r_pos y)) := by
        calc (μ - ((c_norm : ℝ) : ℂ) * a y) * (star (u_vec r_pos y) * u_vec r_pos y) * star (H x y)
            = star (u_vec r_pos y) * ((μ - ((c_norm : ℝ) : ℂ) * a y) * u_vec r_pos y) * star (H x y) := by ring
          _ = star (u_vec r_pos y) * (((c_norm : ℝ) : ℂ) * u_vec r_pos x * H x y) * star (H x y) := by rw [h1]
          _ = _ := by ring
      have h3 : ((p₀ + p₁ : ℝ) : ℂ) * ((μ - ((c_norm : ℝ) : ℂ) * a y) * (star (u_vec r_pos y) * u_vec r_pos y)) * star (H x y) =
          ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * ((γ r_pos : ℝ) : ℂ) * star (H x y) := by
        calc _ = ((p₀ + p₁ : ℝ) : ℂ) * ((μ - ((c_norm : ℝ) : ℂ) * a y) * (star (u_vec r_pos y) * u_vec r_pos y) * star (H x y)) := by ring
          _ = ((c_norm : ℝ) : ℂ) * (H x y * star (H x y)) * (((p₀ + p₁ : ℝ) : ℂ) * (u_vec r_pos x * star (u_vec r_pos y))) := by rw [h2]; ring
          _ = _ := by rw [hEdgeU_s]; ring
      have h4 := mul_right_cancel₀ (star_ne_zero.mpr hHxy) h3
      have hns_u : star (u_vec r_pos y) * u_vec r_pos y = ((Complex.normSq (u_vec r_pos y) : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj]
      have hns_H : H x y * star (H x y) = ((Complex.normSq (H x y) : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj]
      rw [hns_u, hns_H] at h4
      rw [Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_mul, eq_div_iff hPsum_ne]
      linear_combination h4
    have hReX : (μ.re - c_norm * (a x).re) * Complex.normSq (u_vec r_pos x) =
        c_norm * Complex.normSq (H x y) * γ r_pos / (p₀ + p₁) := by
      have h := congrArg Complex.re hStepX
      rw [Complex.ofReal_re] at h
      simpa [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im] using h
    have hReY : (μ.re - c_norm * (a y).re) * Complex.normSq (u_vec r_pos y) =
        c_norm * Complex.normSq (H x y) * γ r_pos / (p₀ + p₁) := by
      have h := congrArg Complex.re hStepY
      rw [Complex.ofReal_re] at h
      simpa [Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im] using h
    have hRHS_pos : 0 < c_norm * Complex.normSq (H x y) * γ r_pos / (p₀ + p₁) :=
      div_pos (mul_pos (mul_pos hc_pos (Complex.normSq_pos.mpr hHxy)) hγ_pos) hPsum_pos
    have h1 : 0 < μ.re - c_norm * (a x).re :=
      pos_of_mul_pos_left (hReX ▸ hRHS_pos) (Complex.normSq_nonneg _)
    have h2 : 0 < μ.re - c_norm * (a y).re :=
      pos_of_mul_pos_left (hReY ▸ hRHS_pos) (Complex.normSq_nonneg _)
    have hAddRe := hSumRe0 x y hHxy
    have hMulRe : c_norm * (a x).re + c_norm * (a y).re = 0 := by linear_combination c_norm * hAddRe
    have hμ_re_pos : 0 < μ.re := by linarith
    exact ⟨μ, hux_ne, huy_ne, hvx_eq, hvy_eq, hμ_unit, hμ_re_pos⟩
  obtain ⟨μ₁, hux₁, _, hvx₁, _, hμ₁u, hμ₁re⟩ := hBlockEig x₁ y₁ hH1 hx₁Act hy₁Act hCol1
  obtain ⟨μ₂, hux₂, _, hvx₂, _, hμ₂u, hμ₂re⟩ := hBlockEig x₂ y₂ hH2 hx₂Act hy₂Act hCol2
  have hCross := hM_cross x₁ x₂ (Or.inl rfl) (Or.inl rfl)
  rw [hvx₁, hvx₂, star_mul] at hCross
  have hFac : (((p₀ : ℝ) : ℂ) + ((p₁ : ℝ) : ℂ) * (star μ₁ * μ₂)) *
      (star (u_vec r_pos x₁) * u_vec r_pos x₂) = 0 := by linear_combination hCross
  have hSum0 := (mul_eq_zero.mp hFac).resolve_right (mul_ne_zero (star_ne_zero.mpr hux₁) hux₂)
  have hProd : star μ₁ * μ₂ = -(((p₀ / p₁ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_div]
    have h1 : ((p₁ : ℝ) : ℂ) * (star μ₁ * μ₂) = -((p₀ : ℝ) : ℂ) := eq_neg_of_add_eq_zero_right hSum0
    rw [← neg_div, eq_div_iff hp1c]; linear_combination h1
  have hNorm1 : Complex.normSq (star μ₁ * μ₂) = 1 := by
    have hns1 : Complex.normSq μ₁ = 1 := by
      have h := congrArg Complex.re hμ₁u
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h; exact h
    have hns2 : Complex.normSq μ₂ = 1 := by
      have h := congrArg Complex.re hμ₂u
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at h; exact h
    rw [map_mul, Complex.star_def, Complex.normSq_conj, hns1, hns2, mul_one]
  have hp01 : p₀ / p₁ = 1 := by
    rw [hProd, Complex.normSq_neg, Complex.normSq_ofReal] at hNorm1
    have hq : 0 < p₀ / p₁ := div_pos hp₀_pos hp₁_pos
    have hFac : (p₀ / p₁ - 1) * (p₀ / p₁ + 1) = 0 := by linear_combination hNorm1
    exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right (by linarith))
  rw [hp01, Complex.ofReal_one] at hProd
  have hμ2eq : μ₂ = -μ₁ := by
    calc μ₂ = (star μ₁ * μ₁) * μ₂ := by rw [hμ₁u, one_mul]
      _ = μ₁ * (star μ₁ * μ₂) := by ring
      _ = μ₁ * (-1) := by rw [hProd]
      _ = -μ₁ := by ring
  have hRe2 : μ₂.re = -μ₁.re := by rw [hμ2eq, Complex.neg_re]
  linarith

private lemma popA_diag_step1_degGe2 (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (g : SiteGate B) (D : GateCNeSetup ctx H g)
    (d_coeff : BusLabel B → BusLabel B → ℂ) (γ : BusLabel B → ℝ)
    (hM_decomp : ∀ r, compressedEffect ctx.ω.matrix (localLiftA g) r = Matrix.diagonal (d_coeff r) + ((γ r : ℝ) : ℂ) • H)
    (hM_diag_ge : ∀ r i, IsActive H i → 0 ≤ (d_coeff r i).re ∧ (d_coeff r i).im = 0)
    (r_pos r_neg : BusLabel B) (hγ_pos : 0 < γ r_pos) (hγ_neg : γ r_neg < 0)
    (x₀ y₀ z₀ : BusLabel B) (hHxy₀ : H x₀ y₀ ≠ 0) (hHxz₀ : H x₀ z₀ ≠ 0) (hyz₀ : y₀ ≠ z₀) : False := by
  obtain ⟨_, _, c_norm, a, W_act, W_g, _, p₀, p₁, hc_pos, _, _,
    _, _, _, _, _, hWactR, _, _, _, hWact_def, hImConst, _, _, hM_act⟩ := D
  have hc_ne : ((c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * W_act k i else 0
  let M : BusLabel B → BusMat B := fun r => compressedEffect ctx.ω.matrix (localLiftA g) r
  let AdjR : BusLabel B → BusLabel B → Prop := fun x y => H x y ≠ 0
  have hAdj_symm : ∀ x y, AdjR x y → AdjR y x := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    change H y x ≠ 0; rw [hS]; exact star_ne_zero.mpr hxy
  let Comp : Set (BusLabel B) := { x | Relation.ReflTransGen AdjR x₀ x }
  have hx₀Mem : x₀ ∈ Comp := Relation.ReflTransGen.refl
  have hy₀Mem : y₀ ∈ Comp := Relation.ReflTransGen.single hHxy₀
  have hz₀Mem : z₀ ∈ Comp := Relation.ReflTransGen.single hHxz₀
  have hxy₀ : x₀ ≠ y₀ := by rintro rfl; exact hHxy₀ (hd x₀)
  have hxz₀ : x₀ ≠ z₀ := by rintro rfl; exact hHxz₀ (hd x₀)
  have hCompAct : ∀ x : Comp, IsActive H x.1 := by
    intro ⟨x, hx⟩
    cases hx with
    | refl => exact ⟨y₀, hHxy₀⟩
    | @tail w _ _ hwx => exact ⟨w, hAdj_symm w _ hwx⟩
  have hImComp : ∀ x : Comp, (a x.1).im = (a x₀).im := by
    intro ⟨x, hx⟩
    induction hx with
    | refl => rfl
    | @tail w u _ hwu ih => exact (hImConst w u hwu).symm.trans ih
  let τ : ℝ := (a x₀).im
  let N : CMatrix Comp Comp := fun x y => if x = y then ((a x.1).re : ℂ) else H x.1 y.1
  have hNh : N.IsHermitian := by
    ext ⟨x, hx⟩ ⟨y, hy⟩
    simp only [Matrix.conjTranspose_apply, N]
    by_cases hxy : (⟨x, hx⟩ : Comp) = ⟨y, hy⟩
    · obtain rfl : x = y := congrArg Subtype.val hxy; simp
    · simp only [hxy, Ne.symm hxy, ↓reduceIte]
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH.eq x) y
  have hW_Comp : ∀ x y : Comp,
      W_act x.1 y.1 = ((c_norm : ℝ) : ℂ) * (N x y + (if x = y then Complex.I * ((τ : ℝ) : ℂ) else 0)) := by
    intro x y
    rw [hWact_def x.1 y.1]
    simp only [hCompAct x, hCompAct y, and_self, ↓reduceIte, N]
    by_cases hxy : x = y
    · subst hxy
      have ha_eq : a x.1 = ((a x.1).re : ℂ) + Complex.I * ((τ : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [τ, hImComp x]
      simp only [↓reduceIte]
      conv_lhs => rw [ha_eq]
    · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
      simp [hxy, hxy']
  have hW_out : ∀ (x : Comp) (k : BusLabel B), k ∉ Comp → W_act x.1 k = 0 := by
    intro x k hk
    have hxk : x.1 ≠ k := fun h => hk (h ▸ x.2)
    have hHxk : H x.1 k = 0 := by
      by_contra h0; exact hk (Relation.ReflTransGen.tail x.2 h0)
    rw [hWact_def x.1 k]
    by_cases hkA : IsActive H k
    · simp [hCompAct x, hkA, hxk, hHxk]
    · simp [hCompAct x, hkA, hxk]
  have hNsq : N * N = ((1 / c_norm ^ 2 - τ ^ 2 : ℝ) : ℂ) • (1 : CMatrix Comp Comp) := by
    ext x y
    have hU := congrFun (congrFun hWactR x.1) y.1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
    have hSumC : ∑ k : BusLabel B, W_act x.1 k * star (W_act y.1 k) =
        ∑ k : Comp, W_act x.1 k.1 * star (W_act y.1 k.1) := by
      rw [← Finset.sum_subset (Finset.filter_subset (fun k : BusLabel B => k ∈ Comp) Finset.univ)]
      · symm
        refine Finset.sum_bij (fun (k : Comp) _ => k.1)
          (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
          (fun k₁ _ k₂ _ h => Subtype.ext h)
          (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
          (fun _ _ => rfl)
      · intro k _ hk
        have hkC : k ∉ Comp := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
        rw [hW_out x k hkC, zero_mul]
    rw [hSumC] at hU
    have hN2 : (N * N) x y + ((τ ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0) =
        ((1 / c_norm ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0) := by
      have hExp : ∑ k : Comp, W_act x.1 k.1 * star (W_act y.1 k.1) =
          ((c_norm : ℝ) : ℂ) ^ 2 * ((N * N) x y + ((τ ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) := by
        have hT : ∀ k : Comp, W_act x.1 k.1 * star (W_act y.1 k.1) =
            ((c_norm : ℝ) : ℂ) ^ 2 * (N x k * N k y +
              (if x = k then Complex.I * ((τ : ℝ) : ℂ) * N k y else 0) +
              (if k = y then -(Complex.I * ((τ : ℝ) : ℂ)) * N x k else 0) +
              (if x = k ∧ k = y then ((τ ^ 2 : ℝ) : ℂ) else 0)) := by
          intro k
          rw [hW_Comp x k, hW_Comp y k]
          have hNky : (starRingEnd ℂ) (N y k) = N k y := by
            simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hNh.eq k) y
          have hI2 : Complex.I * (-Complex.I) = 1 := by simp [Complex.I_mul_I]
          simp only [star_mul, star_add, Complex.star_def, Complex.conj_ofReal]
          by_cases hxk : x = k <;> by_cases hyk : y = k
          · subst hxk; subst hyk
            simp only [↓reduceIte, and_self, Complex.ofReal_pow, map_mul, Complex.conj_I, Complex.conj_ofReal]
            rw [hNky]
            linear_combination (((c_norm : ℝ) : ℂ) ^ 2 * ((τ : ℝ) : ℂ) ^ 2) * hI2
          · subst hxk
            simp only [↓reduceIte, hyk, Ne.symm hyk, and_false, map_zero, add_zero]
            rw [hNky]; ring
          · subst hyk
            simp only [↓reduceIte, hxk, false_and, map_mul, Complex.conj_I, Complex.conj_ofReal, add_zero]
            rw [hNky]; ring
          · simp only [hxk, hyk, Ne.symm hyk, ↓reduceIte, and_self, map_zero, add_zero]
            rw [hNky]; ring
        simp_rw [hT, ← Finset.mul_sum, Finset.sum_add_distrib]
        congr 1
        have hS2 : (∑ k : Comp, if x = k then Complex.I * ((τ : ℝ) : ℂ) * N k y else 0) =
            Complex.I * ((τ : ℝ) : ℂ) * N x y := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro k _ hkx; simp [Ne.symm hkx]
          · intro hm; exact (hm (Finset.mem_univ x)).elim
        have hS3 : (∑ k : Comp, if k = y then -(Complex.I * ((τ : ℝ) : ℂ)) * N x k else 0) =
            -(Complex.I * ((τ : ℝ) : ℂ)) * N x y := by
          rw [Finset.sum_eq_single y]
          · simp
          · intro k _ hky; simp [hky]
          · intro hm; exact (hm (Finset.mem_univ y)).elim
        have hS4 : (∑ k : Comp, if x = k ∧ k = y then ((τ ^ 2 : ℝ) : ℂ) else 0) =
            ((τ ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0) := by
          rw [Finset.sum_eq_single x]
          · by_cases hxy : x = y <;> simp [hxy]
          · intro k _ hkx; simp [Ne.symm hkx]
          · intro hm; exact (hm (Finset.mem_univ x)).elim
        rw [hS2, hS3, hS4, Matrix.mul_apply]; ring
      rw [hExp] at hU
      have hxyIff : (x.1 = y.1) ↔ (x = y) := ⟨fun h => Subtype.ext h, congrArg Subtype.val⟩
      simp only [hxyIff] at hU
      have hc2_ne : ((c_norm : ℝ) : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 hc_ne
      have hMul : ((c_norm : ℝ) : ℂ) ^ 2 * ((N * N) x y + ((τ ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0) -
          ((1 / c_norm ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) = 0 := by
        have hInv : ((c_norm : ℝ) : ℂ) ^ 2 * ((1 / c_norm ^ 2 : ℝ) : ℂ) = 1 := by
          rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_pow, mul_one_div_cancel hc2_ne]
        calc _ = ((c_norm : ℝ) : ℂ) ^ 2 * ((N * N) x y + ((τ ^ 2 : ℝ) : ℂ) * (if x = y then 1 else 0)) -
              (((c_norm : ℝ) : ℂ) ^ 2 * ((1 / c_norm ^ 2 : ℝ) : ℂ)) * (if x = y then 1 else 0) := by ring
          _ = (if x = y then 1 else 0) - 1 * (if x = y then 1 else 0) := by rw [hU, hInv]
          _ = 0 := by ring
      exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hc2_ne)
    simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub]
    linear_combination hN2
  let rC2 : ℝ := 1 / c_norm ^ 2 - τ ^ 2
  have hDiagN2 : ∀ x : Comp, (a x.1).re ^ 2 < rC2 := by
    intro x
    have hEq := congrFun (congrFun hNsq x) x
    simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hEq
    have hRe := congrArg Complex.re hEq
    rw [Complex.ofReal_re] at hRe
    have hTermRe : ∀ k : Comp, (N x k * N k x).re = if x = k then (a x.1).re ^ 2 else Complex.normSq (H x.1 k.1) := by
      intro k
      by_cases hxk : x = k
      · subst hxk; simp [N, sq]
      · simp only [hxk, Ne.symm hxk, ↓reduceIte, N]
        have hHkx : H k.1 x.1 = star (H x.1 k.1) := by
          simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k.1) x.1).symm
        rw [hHkx, Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
    have hSumRe : ∑ k : Comp, (if x = k then (a x.1).re ^ 2 else Complex.normSq (H x.1 k.1)) = rC2 := by
      rw [Complex.re_sum] at hRe
      simp_rw [hTermRe] at hRe
      exact hRe
    obtain ⟨w, hHxw⟩ := hCompAct x
    have hwMem : w ∈ Comp := Relation.ReflTransGen.tail x.2 hHxw
    have hxw : x ≠ ⟨w, hwMem⟩ := fun h => hHxw (by rw [congrArg Subtype.val h]; exact hd w)
    have hPosW : 0 < Complex.normSq (H x.1 w) := Complex.normSq_pos.mpr hHxw
    have hSub : (a x.1).re ^ 2 + Complex.normSq (H x.1 w) ≤
        ∑ k : Comp, (if x = k then (a x.1).re ^ 2 else Complex.normSq (H x.1 k.1)) := by
      have hPair : ({x, ⟨w, hwMem⟩} : Finset Comp) ⊆ Finset.univ := Finset.subset_univ _
      have hLe := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun k : Comp => if x = k then (a x.1).re ^ 2 else Complex.normSq (H x.1 k.1))
        hPair (fun k _ _ => by
        dsimp only
        by_cases hxk : x = k
        · rw [if_pos hxk]; positivity
        · rw [if_neg hxk]; exact Complex.normSq_nonneg _)
      simpa [Finset.sum_pair hxw, hxw] using hLe
    linarith
  have hrC2_pos : 0 < rC2 := lt_of_le_of_lt (sq_nonneg _) (hDiagN2 ⟨x₀, hx₀Mem⟩)
  let rC : ℝ := Real.sqrt rC2
  have hrC_pos : 0 < rC := Real.sqrt_pos.mpr hrC2_pos
  have hrC_sq : rC * rC = rC2 := Real.mul_self_sqrt hrC2_pos.le
  have hAbs_lt : ∀ x : Comp, -rC < (a x.1).re ∧ (a x.1).re < rC := by
    intro x
    have h1 : (a x.1).re ^ 2 < rC * rC := hrC_sq.symm ▸ hDiagN2 x
    constructor
    · by_contra h; push_neg at h
      have h2 : 0 ≤ ((a x.1).re + rC) * ((a x.1).re - rC) :=
        mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith [sq (a x.1).re]
    · by_contra h; push_neg at h
      have h2 : 0 ≤ ((a x.1).re - rC) * ((a x.1).re + rC) :=
        mul_nonneg (by linarith) (by linarith)
      linarith [sq (a x.1).re]
  let V : CMatrix Comp Comp := hNh.eigenvectorUnitary
  have hVL : Vᴴ * V = 1 := Matrix.mem_unitaryGroup_iff'.mp hNh.eigenvectorUnitary.2
  have hVR : V * Vᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp hNh.eigenvectorUnitary.2
  have hSpecN : N = V * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) * Vᴴ := by
    have hS := hNh.spectral_theorem; rw [Unitary.conjStarAlgAut_apply] at hS; exact hS
  have hEvPM : ∀ k : Comp, hNh.eigenvalues k = rC ∨ hNh.eigenvalues k = -rC := by
    intro k
    have hD2 : Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) *
        Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) =
        ((rC2 : ℝ) : ℂ) • (1 : CMatrix Comp Comp) := by
      have hConj : Vᴴ * N * V = Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) := by
        calc Vᴴ * N * V = (Vᴴ * V) * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) * (Vᴴ * V) := by
              conv_lhs => rw [hSpecN]
              simp only [Matrix.mul_assoc]
          _ = _ := by rw [hVL, Matrix.one_mul, Matrix.mul_one]
      calc Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) *
            Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues)
          = (Vᴴ * N * V) * (Vᴴ * N * V) := by rw [hConj]
        _ = Vᴴ * N * (V * Vᴴ) * N * V := by simp only [Matrix.mul_assoc]
        _ = Vᴴ * (N * N) * V := by rw [hVR, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = Vᴴ * (((rC2 : ℝ) : ℂ) • 1) * V := by rw [hNsq]
        _ = ((rC2 : ℝ) : ℂ) • (1 : CMatrix Comp Comp) := by
              rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVL]
    have hk := congrFun (congrFun hD2 k) k
    simp only [Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hk
    have hkR : hNh.eigenvalues k * hNh.eigenvalues k = rC * rC := by
      have : ((hNh.eigenvalues k * hNh.eigenvalues k : ℝ) : ℂ) = ((rC2 : ℝ) : ℂ) := by
        simpa using hk
      rw [hrC_sq]; exact_mod_cast this
    have hFac : (hNh.eigenvalues k - rC) * (hNh.eigenvalues k + rC) = 0 := by linear_combination hkR
    rcases mul_eq_zero.mp hFac with hp | hm
    · exact Or.inl (sub_eq_zero.mp hp)
    · exact Or.inr (eq_neg_of_add_eq_zero_left hm)
  have hKillTwo : ∀ (s : ℝ) (k₁ k₂ : Comp) (r : BusLabel B),
      (s = rC ∨ s = -rC) → k₁ ≠ k₂ →
      hNh.eigenvalues k₁ = s → hNh.eigenvalues k₂ = s →
      0 < s * γ r → False := by
    intro s k₁ k₂ r hs hk12 he1 he2 hsγ
    let e₁ : Comp → ℂ := fun x => V x k₁
    let e₂ : Comp → ℂ := fun x => V x k₂
    let α₁ : ℂ := ∑ x : Comp, u_vec r x.1 * e₁ x
    let α₂ : ℂ := ∑ x : Comp, u_vec r x.1 * e₂ x
    let z : Comp → ℂ := if α₁ = 0 then e₁ else fun x => α₂ * e₁ x - α₁ * e₂ x
    have hz_ne : ∃ x : Comp, z x ≠ 0 := by
      have he1_norm : ∑ x : Comp, star (e₁ x) * e₁ x = 1 := by
        simpa [e₁, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hVL k₁) k₁
      have he2_norm : ∑ x : Comp, star (e₂ x) * e₂ x = 1 := by
        simpa [e₂, Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hVL k₂) k₂
      have he21_orth : ∑ x : Comp, star (e₂ x) * e₁ x = 0 := by
        simpa [e₁, e₂, Matrix.mul_apply, Matrix.conjTranspose_apply, hk12.symm] using congrFun (congrFun hVL k₂) k₁
      by_contra h0; push_neg at h0
      by_cases hα : α₁ = 0
      · have hS0 : ∑ x : Comp, star (e₁ x) * e₁ x = 0 :=
          Finset.sum_eq_zero fun x _ => by have := h0 x; simp [z, hα] at this; simp [this]
        rw [hS0] at he1_norm; exact zero_ne_one he1_norm
      · have hDot : ∑ x : Comp, star (e₂ x) * z x = -α₁ := by
          have hT : ∀ x : Comp, star (e₂ x) * z x =
              α₂ * (star (e₂ x) * e₁ x) - α₁ * (star (e₂ x) * e₂ x) := fun x => by
            simp only [z, hα, ↓reduceIte]; ring
          simp_rw [hT, Finset.sum_sub_distrib, ← Finset.mul_sum, he21_orth, he2_norm]
          ring
        have hDot0 : ∑ x : Comp, star (e₂ x) * z x = 0 :=
          Finset.sum_eq_zero fun x _ => by simp [h0 x]
        rw [hDot0] at hDot; exact hα (neg_eq_zero.mp hDot.symm)
    have hzu : ∑ x : Comp, u_vec r x.1 * z x = 0 := by
      by_cases hα : α₁ = 0
      · simp only [z, hα, ↓reduceIte]; exact hα
      · simp only [z, hα, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ x : Comp, u_vec r x.1 * (α₂ * e₁ x) = α₂ * α₁ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        have h2 : ∑ x : Comp, u_vec r x.1 * (α₁ * e₂ x) = α₁ * α₂ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
        rw [h1, h2]; ring
    have hNV : N * V = V * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) := by
      calc N * V = (V * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) * Vᴴ) * V :=
            congrArg (· * V) hSpecN
        _ = V * Matrix.diagonal (RCLike.ofReal (K := ℂ) ∘ hNh.eigenvalues) * (Vᴴ * V) := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hVL, Matrix.mul_one]
    have hNe : ∀ (k : Comp) (x : Comp), hNh.eigenvalues k = s →
        ∑ y : Comp, N x y * V y k = ((s : ℝ) : ℂ) * V x k := by
      intro k x hek
      have hEq := congrFun (congrFun hNV x) k
      rw [Matrix.mul_diagonal] at hEq
      simpa [Matrix.mul_apply, hek, mul_comm] using hEq
    have hNz : ∀ x : Comp, ∑ y : Comp, N x y * z y = ((s : ℝ) : ℂ) * z x := by
      intro x
      by_cases hα : α₁ = 0
      · simp only [z, hα, ↓reduceIte]; exact hNe k₁ x he1
      · simp only [z, hα, ↓reduceIte, mul_sub, Finset.sum_sub_distrib]
        have h1 : ∑ y : Comp, N x y * (α₂ * e₁ y) = α₂ * (((s : ℝ) : ℂ) * e₁ x) := by
          rw [← hNe k₁ x he1, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        have h2 : ∑ y : Comp, N x y * (α₁ * e₂ y) = α₁ * (((s : ℝ) : ℂ) * e₂ x) := by
          rw [← hNe k₂ x he2, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
        rw [h1, h2]; ring
    have hzv : ∑ x : Comp, v_vec r x.1 * z x = 0 := by
      have hv_comp : ∀ y : Comp, v_vec r y.1 = ∑ x : Comp, u_vec r x.1 * W_act x.1 y.1 := by
        intro y
        simp only [v_vec, hCompAct y, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : BusLabel B => k ∈ Comp) Finset.univ)]
        · symm
          refine Finset.sum_bij (fun (k : Comp) _ => k.1)
            (fun k _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩)
            (fun k₁ _ k₂ _ h => Subtype.ext h)
            (fun k hk => ⟨⟨k, (Finset.mem_filter.mp hk).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · intro k _ hk
          have hkC : k ∉ Comp := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h⟩)
          have hW0 : W_act k y.1 = 0 := by
            have hky : k ≠ y.1 := fun h => hkC (h ▸ y.2)
            have hHky : H k y.1 = 0 := by
              by_contra h0; exact hkC (Relation.ReflTransGen.tail y.2 (hAdj_symm k y.1 h0))
            rw [hWact_def k y.1]
            by_cases hkA : IsActive H k
            · simp [hkA, hCompAct y, hky, hHky]
            · simp [hkA, hCompAct y, hky]
          rw [hW0, mul_zero]
      simp_rw [hv_comp, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hIn : ∀ x : Comp, ∑ y : Comp, u_vec r x.1 * W_act x.1 y.1 * z y =
          ((c_norm : ℝ) : ℂ) * (((s : ℝ) : ℂ) + Complex.I * ((τ : ℝ) : ℂ)) * (u_vec r x.1 * z x) := by
        intro x
        have hWsum : ∑ y : Comp, W_act x.1 y.1 * z y =
            ((c_norm : ℝ) : ℂ) * (((s : ℝ) : ℂ) + Complex.I * ((τ : ℝ) : ℂ)) * z x := by
          have hT : ∀ y : Comp, W_act x.1 y.1 * z y =
              ((c_norm : ℝ) : ℂ) * (N x y * z y + (if x = y then Complex.I * ((τ : ℝ) : ℂ) * z y else 0)) := by
            intro y; rw [hW_Comp x y]; by_cases hxy : x = y <;> simp [hxy] <;> ring
          simp_rw [hT, ← Finset.mul_sum, Finset.sum_add_distrib, hNz x]
          have hD : (∑ y : Comp, if x = y then Complex.I * ((τ : ℝ) : ℂ) * z y else 0) =
              Complex.I * ((τ : ℝ) : ℂ) * z x := by
            rw [Finset.sum_eq_single x]
            · simp
            · intro y _ hyx; simp [Ne.symm hyx]
            · intro hm; exact (hm (Finset.mem_univ x)).elim
          rw [hD]; ring
        calc ∑ y : Comp, u_vec r x.1 * W_act x.1 y.1 * z y
            = u_vec r x.1 * ∑ y : Comp, W_act x.1 y.1 * z y := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = _ := by rw [hWsum]; ring
      simp_rw [hIn, ← Finset.mul_sum, hzu, mul_zero]
    have hQuad0 : ∑ x : Comp, ∑ y : Comp, star (z x) * M r x.1 y.1 * z y = 0 := by
      have hT : ∀ x y : Comp, star (z x) * M r x.1 y.1 * z y =
          ((p₀ : ℝ) : ℂ) * (star (u_vec r x.1 * z x) * (u_vec r y.1 * z y)) +
          ((p₁ : ℝ) : ℂ) * (star (v_vec r x.1 * z x) * (v_vec r y.1 * z y)) := by
        intro x y; dsimp only [M]; rw [hM_act r x.1 y.1 (hCompAct x) (hCompAct y)]; simp only [star_mul]; ring
      simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum, hzu, hzv, mul_zero,
        Finset.sum_const_zero, mul_zero, add_zero]
    have hQuadPos : 0 < (∑ x : Comp, ∑ y : Comp, star (z x) * M r x.1 y.1 * z y).re := by
      have hEq : ∑ x : Comp, ∑ y : Comp, star (z x) * M r x.1 y.1 * z y =
          ∑ x : Comp, (d_coeff r x.1 + ((γ r * (s - (a x.1).re) : ℝ) : ℂ)) * (star (z x) * z x) := by
        have hT : ∀ x y : Comp, star (z x) * M r x.1 y.1 * z y =
            (if x = y then d_coeff r x.1 * (star (z x) * z x) else 0) +
            ((γ r : ℝ) : ℂ) * star (z x) * (N x y * z y) -
            (if x = y then ((γ r * (a x.1).re : ℝ) : ℂ) * (star (z x) * z x) else 0) := by
          intro x y
          have hMxy := congrFun (congrFun (hM_decomp r) x.1) y.1
          simp only [Matrix.add_apply, Matrix.diagonal_apply, Matrix.smul_apply, smul_eq_mul] at hMxy
          dsimp only [M]; rw [hMxy]
          by_cases hxy : x = y
          · subst hxy
            simp only [↓reduceIte, hd x.1, mul_zero, add_zero, N, Complex.ofReal_mul]; ring
          · have hxy' : x.1 ≠ y.1 := fun h => hxy (Subtype.ext h)
            simp only [hxy, hxy', ↓reduceIte, zero_add, N]; ring
        refine Finset.sum_congr rfl fun x _ => ?_
        simp_rw [hT, Finset.sum_sub_distrib, Finset.sum_add_distrib]
        have hS1 : (∑ y : Comp, if x = y then d_coeff r x.1 * (star (z x) * z x) else 0) =
            d_coeff r x.1 * (star (z x) * z x) := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [Ne.symm hyx]
          · intro hm; exact (hm (Finset.mem_univ x)).elim
        have hS2 : (∑ y : Comp, ((γ r : ℝ) : ℂ) * star (z x) * (N x y * z y)) =
            ((γ r : ℝ) : ℂ) * ((s : ℝ) : ℂ) * (star (z x) * z x) := by
          rw [← Finset.mul_sum, hNz x]; ring
        have hS3 : (∑ y : Comp, if x = y then ((γ r * (a x.1).re : ℝ) : ℂ) * (star (z x) * z x) else 0) =
            ((γ r * (a x.1).re : ℝ) : ℂ) * (star (z x) * z x) := by
          rw [Finset.sum_eq_single x]
          · simp
          · intro y _ hyx; simp [Ne.symm hyx]
          · intro hm; exact (hm (Finset.mem_univ x)).elim
        rw [hS1, hS2, hS3]; simp only [Complex.ofReal_mul, Complex.ofReal_sub]; ring
      rw [hEq, Complex.re_sum]
      obtain ⟨x₁, hx₁⟩ := hz_ne
      have hTermPos : ∀ x : Comp, 0 < ((d_coeff r x.1).re + γ r * (s - (a x.1).re)) := by
        intro x
        have hd0 := (hM_diag_ge r x.1 (hCompAct x)).1
        have habs := hAbs_lt x
        rcases hs with rfl | rfl
        · have hγp : 0 < γ r := pos_of_mul_pos_right hsγ hrC_pos.le
          have hP : 0 < γ r * (rC - (a x.1).re) := mul_pos hγp (by linarith)
          linarith
        · have hγn : γ r < 0 := by
            have h1 : 0 < rC * (-γ r) := by linarith
            linarith [pos_of_mul_pos_right h1 hrC_pos.le]
          have hP : 0 < (-γ r) * (rC + (a x.1).re) := mul_pos (by linarith) (by linarith)
          linarith
      have hReTerm : ∀ x : Comp,
          ((d_coeff r x.1 + ((γ r * (s - (a x.1).re) : ℝ) : ℂ)) * (star (z x) * z x)).re =
          ((d_coeff r x.1).re + γ r * (s - (a x.1).re)) * Complex.normSq (z x) := by
        intro x
        have hns : star (z x) * z x = ((Complex.normSq (z x) : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj]
        rw [hns]
        simp [Complex.mul_re, Complex.add_re, Complex.ofReal_re, Complex.ofReal_im]
      simp_rw [hReTerm]
      have hSingle := Finset.single_le_sum (f := fun x : Comp =>
          ((d_coeff r x.1).re + γ r * (s - (a x.1).re)) * Complex.normSq (z x))
        (fun x _ => mul_nonneg (hTermPos x).le (Complex.normSq_nonneg _)) (Finset.mem_univ x₁)
      have hPos1 : 0 < ((d_coeff r x₁.1).re + γ r * (s - (a x₁.1).re)) * Complex.normSq (z x₁) :=
        mul_pos (hTermPos x₁) (Complex.normSq_pos.mpr hx₁)
      linarith
    rw [hQuad0, Complex.zero_re] at hQuadPos
    linarith
  let c₁ : Comp := ⟨x₀, hx₀Mem⟩
  let c₂ : Comp := ⟨y₀, hy₀Mem⟩
  let c₃ : Comp := ⟨z₀, hz₀Mem⟩
  have hc12 : c₁ ≠ c₂ := fun h => hxy₀ (congrArg Subtype.val h)
  have hc13 : c₁ ≠ c₃ := fun h => hxz₀ (congrArg Subtype.val h)
  have hc23 : c₂ ≠ c₃ := fun h => hyz₀ (congrArg Subtype.val h)
  rcases hEvPM c₁ with h1 | h1 <;> rcases hEvPM c₂ with h2 | h2 <;> rcases hEvPM c₃ with h3 | h3
  · exact hKillTwo rC c₁ c₂ r_pos (Or.inl rfl) hc12 h1 h2 (mul_pos hrC_pos hγ_pos)
  · exact hKillTwo rC c₁ c₂ r_pos (Or.inl rfl) hc12 h1 h2 (mul_pos hrC_pos hγ_pos)
  · exact hKillTwo rC c₁ c₃ r_pos (Or.inl rfl) hc13 h1 h3 (mul_pos hrC_pos hγ_pos)
  · exact hKillTwo (-rC) c₂ c₃ r_neg (Or.inr rfl) hc23 h2 h3 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hrC_pos) hγ_neg)
  · exact hKillTwo rC c₂ c₃ r_pos (Or.inl rfl) hc23 h2 h3 (mul_pos hrC_pos hγ_pos)
  · exact hKillTwo (-rC) c₁ c₃ r_neg (Or.inr rfl) hc13 h1 h3 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hrC_pos) hγ_neg)
  · exact hKillTwo (-rC) c₁ c₂ r_neg (Or.inr rfl) hc12 h1 h2 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hrC_pos) hγ_neg)
  · exact hKillTwo (-rC) c₁ c₂ r_neg (Or.inr rfl) hc12 h1 h2 (mul_pos_of_neg_of_neg (neg_lt_zero.mpr hrC_pos) hγ_neg)

private lemma popA_diag_step1 (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (D : GateCNeSetup ctx H g) :
    ∀ (r i j : BusLabel B), i ≠ j → compressedEffect ctx.ω.matrix (localLiftA g) r i j = 0 := by
  have hgU := localLiftA_unitary_pair ctx g hg
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then D.W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * D.W_act k i else 0
  have hM_inSH : ∀ r, InSH H (compressedEffect ctx.ω.matrix (localLiftA g) r) :=
    fun r => compressedEffect_localLiftA_inSH ctx H hH hd hne hKern g hg r
  let d_coeff : BusLabel B → BusLabel B → ℂ := fun r => Classical.choose (hM_inSH r)
  let γc : BusLabel B → ℂ := fun r => (Classical.choose_spec (hM_inSH r)).choose
  have hM_decomp_c : ∀ r, compressedEffect ctx.ω.matrix (localLiftA g) r = Matrix.diagonal (d_coeff r) + γc r • H :=
    fun r => Classical.choose_spec (Classical.choose_spec (hM_inSH r))
  have hγ_real : ∀ r, star (γc r) = γc r := by
    intro r
    obtain ⟨i₀, j₀, hHi₀j₀⟩ : ∃ i j, H i j ≠ 0 := by
      by_contra h; push_neg at h; apply hne; ext i j; exact h i j
    have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hHi₀j₀ (hd i₀)
    have hHji : H j₀ i₀ = star (H i₀ j₀) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j₀) i₀).symm
    have hMh := (compressedEffect_localLiftA_isHermitian ctx g r).eq
    have h1 := congrFun (congrFun hMh i₀) j₀
    rw [Matrix.conjTranspose_apply, hM_decomp_c r] at h1
    simp only [Matrix.add_apply, Matrix.diagonal_apply, hij₀, Ne.symm hij₀, ↓reduceIte, zero_add,
      Matrix.smul_apply, smul_eq_mul, star_mul, hHji, star_star] at h1
    have h2 : (star (γc r) - γc r) * H i₀ j₀ = 0 := by linear_combination h1
    exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hHi₀j₀)
  let γ : BusLabel B → ℝ := fun r => (γc r).re
  have hγ_eq : ∀ r, ((γ r : ℝ) : ℂ) = γc r := fun r => by
    apply Complex.ext
    · simp [γ]
    · have hIm := congrArg Complex.im (hγ_real r)
      simp only [Complex.star_def, Complex.conj_im] at hIm
      simp only [Complex.ofReal_im]; linarith
  have hM_decomp : ∀ r, compressedEffect ctx.ω.matrix (localLiftA g) r =
      Matrix.diagonal (d_coeff r) + ((γ r : ℝ) : ℂ) • H := fun r => by rw [hγ_eq r]; exact hM_decomp_c r
  have hM_diag_ge : ∀ r i, IsActive H i → 0 ≤ (d_coeff r i).re ∧ (d_coeff r i).im = 0 := by
    intro r i hi
    have hEq := congrFun (congrFun (hM_decomp r) i) i
    simp only [Matrix.add_apply, Matrix.diagonal_apply_eq, Matrix.smul_apply, smul_eq_mul,
      hd i, mul_zero, add_zero] at hEq
    rw [D.hM_act r i i hi hi] at hEq
    have h1 : star (u_vec r i) * u_vec r i = ((Complex.normSq (u_vec r i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have h2 : star (v_vec r i) * v_vec r i = ((Complex.normSq (v_vec r i) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj]
    have hEq' : d_coeff r i =
        ((D.p₀ * Complex.normSq (u_vec r i) + D.p₁ * Complex.normSq (v_vec r i) : ℝ) : ℂ) := by
      rw [← hEq]; simp only [Complex.ofReal_add, Complex.ofReal_mul, ← h1, ← h2, u_vec, v_vec]; ring
    rw [hEq']
    refine ⟨?_, by simp⟩
    rw [Complex.ofReal_re]
    exact add_nonneg (mul_nonneg D.hp₀_pos.le (Complex.normSq_nonneg _))
      (mul_nonneg D.hp₁_pos.le (Complex.normSq_nonneg _))
  have hSumγ : ∑ r : BusLabel B, γ r = 0 := by
    obtain ⟨i₀, j₀, hHi₀j₀⟩ : ∃ i j, H i j ≠ 0 := by
      by_contra h; push_neg at h; apply hne; ext i j; exact h i j
    have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hHi₀j₀ (hd i₀)
    have hSum1 := congrFun (congrFun (compressedEffect_localLiftA_sum_eq_one ctx g hgU.1) i₀) j₀
    simp only [Matrix.sum_apply, Matrix.one_apply, hij₀, ↓reduceIte] at hSum1
    have hEq : (∑ r : BusLabel B, ((γ r : ℝ) : ℂ)) * H i₀ j₀ = 0 := by
      rw [Finset.sum_mul]
      calc ∑ r : BusLabel B, ((γ r : ℝ) : ℂ) * H i₀ j₀
          = ∑ r : BusLabel B, compressedEffect ctx.ω.matrix (localLiftA g) r i₀ j₀ :=
              Finset.sum_congr rfl fun r _ => by
                have hE := congrFun (congrFun (hM_decomp r) i₀) j₀
                simp only [Matrix.add_apply, Matrix.diagonal_apply, hij₀, ↓reduceIte, zero_add,
                  Matrix.smul_apply, smul_eq_mul] at hE
                exact hE.symm
        _ = 0 := hSum1
    have hSumC := (mul_eq_zero.mp hEq).resolve_right hHi₀j₀
    have hRe := congrArg Complex.re hSumC
    simpa [Complex.re_sum] using hRe
  have hγ_zero : ∀ r : BusLabel B, γ r = 0 := by
    by_contra hNot0
    push_neg at hNot0
    obtain ⟨r_nz, hr_nz⟩ := hNot0
    have hExPos : ∃ r : BusLabel B, 0 < γ r := by
      by_contra h; push_neg at h
      have hAll0 : ∀ r ∈ Finset.univ, γ r = 0 := by
        have hS : ∑ r ∈ Finset.univ, (-γ r) = 0 := by simp [hSumγ]
        intro r hr
        have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => neg_nonneg.mpr (h x))).mp hS r hr
        linarith
      exact hr_nz (hAll0 r_nz (Finset.mem_univ _))
    have hExNeg : ∃ r : BusLabel B, γ r < 0 := by
      by_contra h; push_neg at h
      have hAll0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => h x)).mp hSumγ r_nz (Finset.mem_univ _)
      exact hr_nz hAll0
    obtain ⟨r_pos, hγ_pos⟩ := hExPos
    obtain ⟨r_neg, hγ_neg⟩ := hExNeg
    by_cases hDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z
    · exact popA_diag_step1_deg1 ctx H hH hd hne hNotSE g D d_coeff γ hM_decomp r_pos hγ_pos hDeg1
    · push_neg at hDeg1
      obtain ⟨x₀, y₀, z₀, hHxy₀, hHxz₀, hyz₀⟩ := hDeg1
      exact popA_diag_step1_degGe2 ctx H hH hd g D d_coeff γ hM_decomp hM_diag_ge
        r_pos r_neg hγ_pos hγ_neg x₀ y₀ z₀ hHxy₀ hHxz₀ hyz₀
  intro r i j hij
  have hE := congrFun (congrFun (hM_decomp r) i) j
  simp only [Matrix.add_apply, Matrix.diagonal_apply, hij, ↓reduceIte, zero_add,
    Matrix.smul_apply, smul_eq_mul, hγ_zero r, Complex.ofReal_zero, zero_mul] at hE
  exact hE

private lemma activeDegOne_step2 (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0)
    (g : SiteGate B) (D : GateCNeSetup ctx H g)
    (hM_diag : ∀ (r i j : BusLabel B), i ≠ j → compressedEffect ctx.ω.matrix (localLiftA g) r i j = 0) :
    ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z := by
  obtain ⟨_, _, c_norm, _, W_act, W_g, _, p₀, p₁, hc_pos, hp₀_pos, hp₁_pos,
    _, _, _, _, _, hWactR, hWgL, _, _, hWact_def, _, _, _, hM_act⟩ := D
  have hc_ne : ((c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * W_act k i else 0
  let M : BusLabel B → BusMat B := fun r => compressedEffect ctx.ω.matrix (localLiftA g) r
  let AdjR : BusLabel B → BusLabel B → Prop := fun x y => H x y ≠ 0
  have hAdj_symm : ∀ x y, AdjR x y → AdjR y x := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    change H y x ≠ 0; rw [hS]; exact star_ne_zero.mpr hxy
  have hAtMost2 : ∀ (r i₁ i₂ i₃ : BusLabel B),
      IsActive H i₁ → IsActive H i₂ → IsActive H i₃ →
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (u_vec r i₁ ≠ 0 ∨ v_vec r i₁ ≠ 0) →
      (u_vec r i₂ ≠ 0 ∨ v_vec r i₂ ≠ 0) →
      (u_vec r i₃ ≠ 0 ∨ v_vec r i₃ ≠ 0) → False := by
    intro r i₁ i₂ i₃ ha1 ha2 ha3 h12 h13 h23 hn1 hn2 hn3
    let pts : Fin 3 → BusLabel B := ![i₁, i₂, i₃]
    refine complex2_not_three_pairwise_orth hp₀_pos hp₁_pos
      (u := fun k => u_vec r (pts k)) (v := fun k => v_vec r (pts k)) ?_ ?_
    · intro k; fin_cases k <;> assumption
    · intro j k hjk
      have hne_pts : pts j ≠ pts k := by
        fin_cases j <;> fin_cases k <;> simp [pts, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hjk ⊢
      have ha_j : IsActive H (pts j) := by fin_cases j <;> assumption
      have ha_k : IsActive H (pts k) := by fin_cases k <;> assumption
      rw [← hM_act r (pts j) (pts k) ha_j ha_k]
      exact hM_diag r (pts j) (pts k) hne_pts
  by_contra hNotDeg1
  push_neg at hNotDeg1
  obtain ⟨x₀, y₀, z₀, hHxy₀, hHxz₀, hyz₀⟩ := hNotDeg1
  let Comp : Set (BusLabel B) := { x | Relation.ReflTransGen AdjR x₀ x }
  have hx₀Mem : x₀ ∈ Comp := Relation.ReflTransGen.refl
  have hy₀Mem : y₀ ∈ Comp := Relation.ReflTransGen.single hHxy₀
  have hz₀Mem : z₀ ∈ Comp := Relation.ReflTransGen.single hHxz₀
  have hCompAct : ∀ x : Comp, IsActive H x.1 := by
    intro ⟨x, hx⟩
    cases hx with
    | refl => exact ⟨y₀, hHxy₀⟩
    | @tail w _ _ hwx => exact ⟨w, hAdj_symm w _ hwx⟩
  obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, W_g r x₀ ≠ 0 := by
    by_contra h; push_neg at h
    have h1 := congrFun (congrFun hWgL x₀) x₀
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
  have hu₀_ne : u_vec r₀ x₀ ≠ 0 := by simpa [u_vec, hCompAct ⟨x₀, hx₀Mem⟩] using hr₀
  suffices hF : False from hF
  · by_cases hEx2 : ∃ x₁ : BusLabel B, x₁ ∈ Comp ∧ x₁ ≠ x₀ ∧ (u_vec r₀ x₁ ≠ 0 ∨ v_vec r₀ x₁ ≠ 0)
    · obtain ⟨x₁, hx₁Mem, hx₁ne, hx₁nz⟩ := hEx2
      -- Every `z ∈ Comp \ {x₀, x₁}` has `u_vec r₀ z = 0 ∧ v_vec r₀ z = 0`!
      have hZeroOut : ∀ z : BusLabel B, z ∈ Comp → z ≠ x₀ → z ≠ x₁ →
          u_vec r₀ z = 0 ∧ v_vec r₀ z = 0 := by
        intro z hzC hzx0 hzx1
        by_contra h; push_neg at h
        have hnz : u_vec r₀ z ≠ 0 ∨ v_vec r₀ z ≠ 0 := by
          by_cases hu : u_vec r₀ z = 0
          · exact Or.inr (h hu)
          · exact Or.inl hu
        exact hAtMost2 r₀ x₀ x₁ z (hCompAct ⟨x₀, hx₀Mem⟩) (hCompAct ⟨x₁, hx₁Mem⟩) (hCompAct ⟨z, hzC⟩)
          hx₁ne.symm hzx0.symm hzx1.symm (Or.inl hu₀_ne) hx₁nz hnz
      -- Look at `Comp \ {x₀, x₁}`: since `x₀, y₀, z₀ ∈ Comp` are 3 distinct elements, `Comp \ {x₀, x₁}` is nonempty!
      -- Since `Comp` is connected, SOME edge `(s, z)` crosses from `{x₀, x₁}` to `Comp \ {x₀, x₁}`!
      have hExCross : ∃ s z : BusLabel B, (s = x₀ ∨ s = x₁) ∧ z ∈ Comp ∧ z ≠ x₀ ∧ z ≠ x₁ ∧ H s z ≠ 0 := by
        have hExOut : ∃ w : BusLabel B, w ∈ Comp ∧ w ≠ x₀ ∧ w ≠ x₁ := by
          by_cases hy : y₀ ≠ x₁
          · exact ⟨y₀, hy₀Mem, fun h => hHxy₀ (h ▸ hd y₀), hy⟩
          · push_neg at hy; subst hy
            exact ⟨z₀, hz₀Mem, fun h => hHxz₀ (h ▸ hd z₀), hyz₀.symm⟩
        obtain ⟨w, hwC, hwx0, hwx1⟩ := hExOut
        -- Walk along path from `x₀` to `w` to find the FIRST exit from `{x₀, x₁}`!
        have hWalk : ∀ u : BusLabel B, Relation.ReflTransGen AdjR x₀ u → u ≠ x₀ → u ≠ x₁ →
            ∃ s z : BusLabel B, (s = x₀ ∨ s = x₁) ∧ z ∈ Comp ∧ z ≠ x₀ ∧ z ≠ x₁ ∧ H s z ≠ 0 := by
          intro u hu
          induction hu with
          | refl => intro h0; exact (h0 rfl).elim
          | @tail p q hp hpq ih =>
            intro hqx0 hqx1
            by_cases hpIn : p = x₀ ∨ p = x₁
            · exact ⟨p, q, hpIn, Relation.ReflTransGen.tail hp hpq, hqx0, hqx1, hpq⟩
            · push_neg at hpIn
              exact ih hpIn.1 hpIn.2
        exact hWalk w hwC hwx0 hwx1
      obtain ⟨s, z, hs, hzC, hzx0, hzx1, hHsz⟩ := hExCross
      -- Now `v_vec r₀ z = 0` gives `u_vec r₀ x₀ * H x₀ z + u_vec r₀ x₁ * H x₁ z = 0`!
      have hv_on_out : ∀ w : BusLabel B, w ∈ Comp → w ≠ x₀ → w ≠ x₁ →
          u_vec r₀ x₀ * H x₀ w + u_vec r₀ x₁ * H x₁ w = 0 := by
        intro w hwC hwx0 hwx1
        have hvw0 := (hZeroOut w hwC hwx0 hwx1).2
        simp only [v_vec, hCompAct ⟨w, hwC⟩, ↓reduceIte] at hvw0
        have hSum2 : ∑ k : BusLabel B, u_vec r₀ k * W_act k w =
            u_vec r₀ x₀ * W_act x₀ w + u_vec r₀ x₁ * W_act x₁ w := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair hx₁ne.symm]
          · intro k _ hk
            have hkx0 : k ≠ x₀ := fun h => hk (by simp [h])
            have hkx1 : k ≠ x₁ := fun h => hk (by simp [h])
            by_cases hkC : k ∈ Comp
            · rw [(hZeroOut k hkC hkx0 hkx1).1, zero_mul]
            · have hkw : k ≠ w := fun h => hkC (h ▸ hwC)
              have hHkw : H k w = 0 := by
                by_contra h0; exact hkC (Relation.ReflTransGen.tail hwC (hAdj_symm k w h0))
              rw [hWact_def k w]
              by_cases hkA : IsActive H k
              · simp [hkA, hCompAct ⟨w, hwC⟩, hkw, hHkw]
              · simp [hkA, hCompAct ⟨w, hwC⟩, hkw]
        rw [hSum2, hWact_def x₀ w, hWact_def x₁ w] at hvw0
        simp only [hCompAct ⟨x₀, hx₀Mem⟩, hCompAct ⟨x₁, hx₁Mem⟩, hCompAct ⟨w, hwC⟩, and_self,
          ↓reduceIte, hwx0.symm, hwx1.symm] at hvw0
        have hFac : ((c_norm : ℝ) : ℂ) * (u_vec r₀ x₀ * H x₀ w + u_vec r₀ x₁ * H x₁ w) = 0 := by
          linear_combination hvw0
        exact (mul_eq_zero.mp hFac).resolve_left hc_ne
      -- Wait: ALSO `(v_vec ᵥ* W_actᴴ) w = u_vec w = 0` for `w ∉ {x₀, x₁}` gives
      -- `v_vec r₀ x₀ * H x₀ w + v_vec r₀ x₁ * H x₁ w = 0`!!
      have hu_on_out : ∀ w : BusLabel B, w ∈ Comp → w ≠ x₀ → w ≠ x₁ →
          v_vec r₀ x₀ * H x₀ w + v_vec r₀ x₁ * H x₁ w = 0 := by
        intro w hwC hwx0 hwx1
        have huw0 : ∑ k : BusLabel B, v_vec r₀ k * star (W_act w k) = 0 := by
          have h1 : ∑ k : BusLabel B, v_vec r₀ k * star (W_act w k) = u_vec r₀ w := by
            have hT : ∀ k : BusLabel B, v_vec r₀ k * star (W_act w k) =
                ∑ l : BusLabel B, u_vec r₀ l * (W_act l k * star (W_act w k)) := by
              intro k
              by_cases hkA : IsActive H k
              · simp only [v_vec, hkA, ↓reduceIte, Finset.sum_mul]
                refine Finset.sum_congr rfl fun l _ => by ring
              · have hwk : w ≠ k := fun h => hkA (h ▸ hCompAct ⟨w, hwC⟩)
                simp [v_vec, hkA, hWact_def w k, hCompAct ⟨w, hwC⟩, hwk]
            simp_rw [hT]
            rw [Finset.sum_comm]
            have hWsum : ∀ l : BusLabel B, ∑ k : BusLabel B, u_vec r₀ l * (W_act l k * star (W_act w k)) =
                if l = w then u_vec r₀ w else 0 := by
              intro l
              rw [← Finset.mul_sum]
              have hU := congrFun (congrFun hWactR l) w
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hU
              rw [hU]; by_cases hlw : l = w <;> simp [hlw]
            simp_rw [hWsum]
            rw [Finset.sum_eq_single w]
            · simp
            · intro l _ hlw; simp [hlw]
            · intro hm; exact (hm (Finset.mem_univ w)).elim
          rw [h1]; exact (hZeroOut w hwC hwx0 hwx1).1
        have hSum2 : ∑ k : BusLabel B, v_vec r₀ k * star (W_act w k) =
            v_vec r₀ x₀ * star (W_act w x₀) + v_vec r₀ x₁ * star (W_act w x₁) := by
          rw [← Finset.sum_subset (Finset.subset_univ ({x₀, x₁} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair hx₁ne.symm]
          · intro k _ hk
            have hkx0 : k ≠ x₀ := fun h => hk (by simp [h])
            have hkx1 : k ≠ x₁ := fun h => hk (by simp [h])
            by_cases hkC : k ∈ Comp
            · rw [(hZeroOut k hkC hkx0 hkx1).2, zero_mul]
            · have hwk : w ≠ k := fun h => hkC (h ▸ hwC)
              have hHwk : H w k = 0 := by
                by_contra h0; exact hkC (Relation.ReflTransGen.tail hwC h0)
              rw [hWact_def w k]
              by_cases hkA : IsActive H k
              · simp [hkA, hCompAct ⟨w, hwC⟩, hwk, hHwk]
              · simp [hkA, hCompAct ⟨w, hwC⟩, hwk]
        rw [hSum2, hWact_def w x₀, hWact_def w x₁] at huw0
        simp only [hCompAct ⟨x₀, hx₀Mem⟩, hCompAct ⟨x₁, hx₁Mem⟩, hCompAct ⟨w, hwC⟩, and_self,
          ↓reduceIte, hwx0, hwx1, star_mul, Complex.star_def, Complex.conj_ofReal] at huw0
        have hH0 : (starRingEnd ℂ) (H w x₀) = H x₀ w := by
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq x₀) w
        have hH1 : (starRingEnd ℂ) (H w x₁) = H x₁ w := by
          simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hH.eq x₁) w
        rw [hH0, hH1] at huw0
        have hFac : ((c_norm : ℝ) : ℂ) * (v_vec r₀ x₀ * H x₀ w + v_vec r₀ x₁ * H x₁ w) = 0 := by
          linear_combination huw0
        exact (mul_eq_zero.mp hFac).resolve_left hc_ne
      -- From `u_r x₀ * H x₀ z + u_r x₁ * H x₁ z = 0` AND `v_r x₀ * H x₀ z + v_r x₁ * H x₁ z = 0` with `(H x₀ z, H x₁ z) ≠ (0, 0)`:
      -- `(u_r x₀, u_r x₁)` and `(v_r x₀, v_r x₁)` are COLLINEAR (`u_r x₀ * v_r x₁ = u_r x₁ * v_r x₀`)!
      -- AND `M r₀ x₀ x₁ = 0` (`p₀ * star (u_r x₀) * u_r x₁ + p₁ * star (v_r x₀) * v_r x₁ = 0`)!
      -- Since `u_r x₀ ≠ 0`, collinearity + orthogonality forces `u_r x₁ = 0 ∧ v_r x₁ = 0` — CONTRADICTING `hx₁nz`!!
      have hDet : u_vec r₀ x₀ * v_vec r₀ x₁ = u_vec r₀ x₁ * v_vec r₀ x₀ := by
        have h1 := hv_on_out z hzC hzx0 hzx1
        have h2 := hu_on_out z hzC hzx0 hzx1
        rcases hs with hs | hs
        · rw [hs] at hHsz
          have hMul : H x₀ z * (u_vec r₀ x₀ * v_vec r₀ x₁ - u_vec r₀ x₁ * v_vec r₀ x₀) = 0 := by
            linear_combination v_vec r₀ x₁ * h1 - u_vec r₀ x₁ * h2
          exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hHsz)
        · rw [hs] at hHsz
          have hMul : H x₁ z * (u_vec r₀ x₀ * v_vec r₀ x₁ - u_vec r₀ x₁ * v_vec r₀ x₀) = 0 := by
            linear_combination u_vec r₀ x₀ * h2 - v_vec r₀ x₀ * h1
          exact sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_left hHsz)
      have hOrth01 := hM_diag r₀ x₀ x₁ hx₁ne.symm
      rw [hM_act r₀ x₀ x₁ (hCompAct ⟨x₀, hx₀Mem⟩) (hCompAct ⟨x₁, hx₁Mem⟩)] at hOrth01
      have hMul : (((p₀ : ℝ) : ℂ) * (star (u_vec r₀ x₀) * u_vec r₀ x₀) +
          ((p₁ : ℝ) : ℂ) * (star (v_vec r₀ x₀) * v_vec r₀ x₀)) * u_vec r₀ x₁ = 0 := by
        calc _ = u_vec r₀ x₀ * (((p₀ : ℝ) : ℂ) * star (u_vec r₀ x₀) * u_vec r₀ x₁) +
              ((p₁ : ℝ) : ℂ) * star (v_vec r₀ x₀) * (u_vec r₀ x₁ * v_vec r₀ x₀) := by ring
          _ = u_vec r₀ x₀ * (((p₀ : ℝ) : ℂ) * star (u_vec r₀ x₀) * u_vec r₀ x₁) +
              ((p₁ : ℝ) : ℂ) * star (v_vec r₀ x₀) * (u_vec r₀ x₀ * v_vec r₀ x₁) := by rw [← hDet]
          _ = u_vec r₀ x₀ * (((p₀ : ℝ) : ℂ) * star (u_vec r₀ x₀) * u_vec r₀ x₁ +
              ((p₁ : ℝ) : ℂ) * star (v_vec r₀ x₀) * v_vec r₀ x₁) := by ring
          _ = 0 := by rw [hOrth01, mul_zero]
      have hPos : (((p₀ : ℝ) : ℂ) * (star (u_vec r₀ x₀) * u_vec r₀ x₀) +
          ((p₁ : ℝ) : ℂ) * (star (v_vec r₀ x₀) * v_vec r₀ x₀)) ≠ 0 := by
        intro h0
        have hRe := congrArg Complex.re h0
        have h1 : (star (u_vec r₀ x₀) * u_vec r₀ x₀).re = Complex.normSq (u_vec r₀ x₀) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have h2 : (star (v_vec r₀ x₀) * v_vec r₀ x₀).re = Complex.normSq (v_vec r₀ x₀) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        have hRe' : p₀ * Complex.normSq (u_vec r₀ x₀) + p₁ * Complex.normSq (v_vec r₀ x₀) = 0 := by
          simpa [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, h1, h2] using hRe
        have hA : 0 < p₀ * Complex.normSq (u_vec r₀ x₀) := mul_pos hp₀_pos (Complex.normSq_pos.mpr hu₀_ne)
        have hB : 0 ≤ p₁ * Complex.normSq (v_vec r₀ x₀) := mul_nonneg hp₁_pos.le (Complex.normSq_nonneg _)
        linarith
      have hux1 : u_vec r₀ x₁ = 0 := (mul_eq_zero.mp hMul).resolve_left hPos
      have hvx1 : v_vec r₀ x₁ = 0 := by
        rw [hux1, zero_mul] at hDet; exact (mul_eq_zero.mp hDet).resolve_left hu₀_ne
      rcases hx₁nz with h | h <;> contradiction
    · -- No `x₁ ∈ Comp \ {x₀}` has `u_vec r₀ x₁ ≠ 0 ∨ v_vec r₀ x₁ ≠ 0`:
      -- Then `v_vec r₀ y₀ = u_vec r₀ x₀ * c_norm * H x₀ y₀ = 0`, contradicting `u_vec r₀ x₀ ≠ 0, c_norm > 0, H x₀ y₀ ≠ 0`!
      push_neg at hEx2
      have hxy₀ : x₀ ≠ y₀ := by rintro rfl; exact hHxy₀ (hd x₀)
      have hvy0 := (hEx2 y₀ hy₀Mem hxy₀.symm).2
      simp only [v_vec, hCompAct ⟨y₀, hy₀Mem⟩, ↓reduceIte] at hvy0
      have hSum1 : ∑ k : BusLabel B, u_vec r₀ k * W_act k y₀ = u_vec r₀ x₀ * W_act x₀ y₀ := by
        rw [Finset.sum_eq_single x₀]
        · intro k _ hkx
          by_cases hkC : k ∈ Comp
          · rw [(hEx2 k hkC hkx).1, zero_mul]
          · have hky : k ≠ y₀ := fun h => hkC (h ▸ hy₀Mem)
            have hHky : H k y₀ = 0 := by
              by_contra h0; exact hkC (Relation.ReflTransGen.tail hy₀Mem (hAdj_symm k y₀ h0))
            rw [hWact_def k y₀]
            by_cases hkA : IsActive H k
            · simp [hkA, hCompAct ⟨y₀, hy₀Mem⟩, hky, hHky]
            · simp [hkA, hCompAct ⟨y₀, hy₀Mem⟩, hky]
        · intro hm; exact (hm (Finset.mem_univ x₀)).elim
      rw [hSum1, hWact_def x₀ y₀] at hvy0
      simp only [hCompAct ⟨x₀, hx₀Mem⟩, hCompAct ⟨y₀, hy₀Mem⟩, and_self, ↓reduceIte, hxy₀] at hvy0
      exact mul_ne_zero hu₀_ne (mul_ne_zero hc_ne hHxy₀) hvy0

private lemma preservesHBlocks_step3 (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hCne : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0)
    (D : GateCNeSetup ctx H g)
    (hM_diag : ∀ (r i j : BusLabel B), i ≠ j → compressedEffect ctx.ω.matrix (localLiftA g) r i j = 0)
    (hActiveDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z) :
    PreservesHBlocks H (localLiftA g) ∧ (∃ E₀ : QMat, alphaOff H gᴴ E₀ ≠ 0) := by
  have hgU := localLiftA_unitary_pair ctx g hg
  obtain ⟨U₀, U₁, c_norm, a, W_act, W_g, U_inact, p₀, p₁, hc_pos, hp₀_pos, hp₁_pos,
    hU₀L, hU₀R, hU₁L, hU₁R, _, hWactR, hWgL, hWgR, hUinact, hWact_def, _, hg_fac, hg_act, hM_act⟩ := D
  have hc_ne : ((c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hc_pos.ne'
  let u_vec : BusLabel B → BusLabel B → ℂ := fun r i => if IsActive H i then W_g r i else 0
  let v_vec : BusLabel B → BusLabel B → ℂ := fun r i =>
    if IsActive H i then ∑ k : BusLabel B, u_vec r k * W_act k i else 0
  let M : BusLabel B → BusMat B := fun r => compressedEffect ctx.ω.matrix (localLiftA g) r
  have hAdj_symm : ∀ x y, H x y ≠ 0 → H y x ≠ 0 := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    rw [hS]; exact star_ne_zero.mpr hxy
  have hAtMost2 : ∀ (r i₁ i₂ i₃ : BusLabel B),
      IsActive H i₁ → IsActive H i₂ → IsActive H i₃ →
      i₁ ≠ i₂ → i₁ ≠ i₃ → i₂ ≠ i₃ →
      (u_vec r i₁ ≠ 0 ∨ v_vec r i₁ ≠ 0) →
      (u_vec r i₂ ≠ 0 ∨ v_vec r i₂ ≠ 0) →
      (u_vec r i₃ ≠ 0 ∨ v_vec r i₃ ≠ 0) → False := by
    intro r i₁ i₂ i₃ ha1 ha2 ha3 h12 h13 h23 hn1 hn2 hn3
    let pts : Fin 3 → BusLabel B := ![i₁, i₂, i₃]
    refine complex2_not_three_pairwise_orth hp₀_pos hp₁_pos
      (u := fun k => u_vec r (pts k)) (v := fun k => v_vec r (pts k)) ?_ ?_
    · intro k; fin_cases k <;> assumption
    · intro j k hjk
      have hne_pts : pts j ≠ pts k := by
        fin_cases j <;> fin_cases k <;> simp [pts, h12, h13, h23, h12.symm, h13.symm, h23.symm] at hjk ⊢
      have ha_j : IsActive H (pts j) := by fin_cases j <;> assumption
      have ha_k : IsActive H (pts k) := by fin_cases k <;> assumption
      rw [← hM_act r (pts j) (pts k) ha_j ha_k]
      exact hM_diag r (pts j) (pts k) hne_pts
  -- **STEP 4: `W_g` is block-diagonal on `act ⊕ inact`, strictly monomial on `inact`, and `C_{gᴴ} ≠ 0`!**
  have hgH : localLiftA gᴴ ∈ ctx.G := by
    have h1 := ctx.hG_adj (localLiftA g) hg
    have hAdj : (localLiftA g)ᴴ = localLiftA gᴴ := by
      ext ⟨⟨a₁, b₁⟩, c₁⟩ ⟨⟨a₂, b₂⟩, c₂⟩
      by_cases hb : b₁ = b₂ <;> simp [Matrix.conjTranspose_apply,
        HeadlineShadowGQFTExclusion.localLiftA_apply, hb, eq_comm]
    rwa [hAdj] at h1
  -- 4a. `W_g s k = 0` whenever `s` is inactive and `k` is active:
  have hWg_inact_act : ∀ (s k : BusLabel B), ¬ IsActive H s → IsActive H k → W_g s k = 0 := by
    intro s k hs hk
    by_contra hsk
    have hH2ss : (H * H) s s = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => ?_
      have hHsl : H s l = 0 := by by_contra h0; exact hs ⟨l, h0⟩
      rw [hHsl, zero_mul]
    let E01 : QMat := Matrix.of fun p q => if p = 0 ∧ q = 1 then 1 else 0
    let S_op : QMat := U₁ * E01 * U₁ᴴ
    let S₀ : QMat := U₀ * E01 * U₀ᴴ
    have hE01_norm : (E01 * E01ᴴ).trace = 1 := by
      have hE : E01 * E01ᴴ = Matrix.of fun p q => if p = 0 ∧ q = 0 then 1 else 0 := by
        ext p q; fin_cases p <;> fin_cases q <;> simp [E01, Matrix.mul_apply]
      rw [hE]; simp [Matrix.trace, Matrix.diag_apply]
    have hUnitFrob : ∀ U : QMat, Uᴴ * U = 1 → U * Uᴴ = 1 → frobNorm (U * E01 * Uᴴ) = 1 := by
      intro U hUL hUR
      have hTr : ((U * E01 * Uᴴ) * (U * E01 * Uᴴ)ᴴ).trace = 1 := by
        have hM : (U * E01 * Uᴴ) * (U * E01 * Uᴴ)ᴴ = U * (E01 * E01ᴴ) * Uᴴ := by
          calc (U * E01 * Uᴴ) * (U * E01 * Uᴴ)ᴴ
              = U * E01 * (Uᴴ * U) * E01ᴴ * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = U * (E01 * E01ᴴ) * Uᴴ := by rw [hUL, Matrix.mul_one]; simp [Matrix.mul_assoc]
        rw [hM, Matrix.trace_mul_cycle, hUL, Matrix.one_mul, hE01_norm]
      rw [frobNorm, frobNormSq_eq_trace_re, hTr, Complex.one_re, Real.sqrt_one]
    have hS₀_frob : frobNorm S₀ = 1 := hUnitFrob U₀ hU₀L hU₀R
    have hS_tr : (S_op * S_opᴴ).trace = 1 := by
      have hM : S_op * S_opᴴ = U₁ * (E01 * E01ᴴ) * U₁ᴴ := by
        calc S_op * S_opᴴ = U₁ * E01 * (U₁ᴴ * U₁) * E01ᴴ * U₁ᴴ := by
              simp [S_op, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = U₁ * (E01 * E01ᴴ) * U₁ᴴ := by rw [hU₁L, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hM, Matrix.trace_mul_cycle, hU₁L, Matrix.one_mul, hE01_norm]
    have hΦ_frob : frobNorm (alphaDiag gᴴ s S_op) = 1 := by
      obtain ⟨Vs, hVsL, hVsR, hVs⟩ := qmat_unital_star_hom_inner (alphaDiag gᴴ s)
        (alphaDiag_add gᴴ s) (alphaDiag_smul gᴴ s)
        (alphaDiag_one gᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hgU.2) s)
        (fun E F => by
          have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern gᴴ hgH s E F
          rw [hH2ss, zero_smul, add_zero] at h1; exact h1)
        (alphaDiag_conjTranspose gᴴ s)
      have hTr : (alphaDiag gᴴ s S_op * (alphaDiag gᴴ s S_op)ᴴ).trace = 1 := by
        rw [hVs]
        have hM : (Vsᴴ * S_op * Vs) * (Vsᴴ * S_op * Vs)ᴴ = Vsᴴ * (S_op * S_opᴴ) * Vs := by
          calc (Vsᴴ * S_op * Vs) * (Vsᴴ * S_op * Vs)ᴴ
              = Vsᴴ * S_op * (Vs * Vsᴴ) * S_opᴴ * Vs := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = Vsᴴ * (S_op * S_opᴴ) * Vs := by rw [hVsR, Matrix.mul_one]; simp [Matrix.mul_assoc]
        rw [hM, Matrix.trace_mul_cycle, hVsR, Matrix.one_mul, hS_tr]
      rw [frobNorm, frobNormSq_eq_trace_re, hTr, Complex.one_re, Real.sqrt_one]
    -- Compute `alphaDiag gᴴ s S_op = z_act • S₀ + ∑_{l inact} |W_g s l|² • (U_inact l * S_op * (U_inact l)ᴴ)`:
    let z_act : ℂ := ∑ l : BusLabel B, u_vec s l * star (v_vec s l)
    have hΦ_eq : alphaDiag gᴴ s S_op = z_act • S₀ +
        ∑ l : BusLabel B, if ¬ IsActive H l then
          ((Complex.normSq (W_g s l) : ℝ) : ℂ) • (U_inact l * S_op * (U_inact l)ᴴ) else 0 := by
      have hg_inact_s : ∀ (a_q p : Qubit) (l : BusLabel B), ¬ IsActive H l →
          g (a_q, s) (p, l) = W_g s l * U_inact l a_q p := by
        intro a_q p l hl; rw [hg_fac]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single a_q]
        · simp only [↓reduceIte, one_mul]
          rw [Finset.sum_eq_single l]
          · simp [gateHat, hl]
          · intro m _ hml; simp [gateHat, hl, hml]
          · intro hm; exact (hm (Finset.mem_univ l)).elim
        · intro b _ hba; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hba]
        · intro hm; exact (hm (Finset.mem_univ a_q)).elim
      have hS_ent : ∀ a₁ a₂ : Qubit, S_op a₁ a₂ = U₁ a₁ 0 * star (U₁ a₂ 1) := by
        intro a₁ a₂
        simp only [S_op, E01, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        simp
      have hS₀_ent : ∀ p q : Qubit, S₀ p q = U₀ p 0 * star (U₀ q 1) := by
        intro p q
        simp only [S₀, E01, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
        simp
      have hU1_00 : ∑ a₁ : Qubit, star (U₁ a₁ 0) * U₁ a₁ 0 = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₁L 0) 0
      have hU1_10 : ∑ a₁ : Qubit, star (U₁ a₁ 1) * U₁ a₁ 0 = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU₁L 1) 0
      have hU1_01 : ∑ a₂ : Qubit, U₁ a₂ 0 * star (U₁ a₂ 1) = 0 := by
        have h1 := congrFun (congrFun hU₁L 1) 0
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h1
      have hU1_11 : ∑ a₂ : Qubit, U₁ a₂ 1 * star (U₁ a₂ 1) = 1 := by
        have h1 := congrFun (congrFun hU₁L 1) 1
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h1
      ext p q
      have hG : (gᴴ)ᴴ = g := Matrix.conjTranspose_conjTranspose g
      simp only [alphaDiag, hG, Matrix.add_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
      have hLHS : (g * (S_op ⊗ₖ (1 : BusMat B)) * gᴴ) (p, s) (q, s) =
          ∑ l : BusLabel B, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
            g (p, s) (a₁, l) * S_op a₁ a₂ * star (g (q, s) (a₂, l)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hIn : ∀ a₂ : Qubit,
            (∑ x : Qubit, ∑ y : BusLabel B, g (p, s) (x, y) * (S_op x a₂ * (if y = l then 1 else 0))) =
            ∑ a₁ : Qubit, g (p, s) (a₁, l) * S_op a₁ a₂ := fun a₂ => by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single l]
          · simp
          · intro y _ hyl; simp [hyl]
          · intro hm; exact (hm (Finset.mem_univ l)).elim
        simp_rw [hIn, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hLHS]
      have hSplitTerm : ∀ l : BusLabel B,
          (∑ a₁ : Qubit, ∑ a₂ : Qubit, g (p, s) (a₁, l) * S_op a₁ a₂ * star (g (q, s) (a₂, l))) =
          u_vec s l * star (v_vec s l) * S₀ p q +
          (if ¬ IsActive H l then ((Complex.normSq (W_g s l) : ℝ) : ℂ) * (U_inact l * S_op * (U_inact l)ᴴ) p q else 0) := by
        intro l
        by_cases hl : IsActive H l
        · simp only [hl, not_true_eq_false, ↓reduceIte, add_zero, hS₀_ent p q]
          have hSumA : (∑ a₁ : Qubit, ∑ a₂ : Qubit, g (p, s) (a₁, l) * S_op a₁ a₂ * star (g (q, s) (a₂, l))) =
              (∑ a₁ : Qubit, g (p, s) (a₁, l) * U₁ a₁ 0) * (∑ a₂ : Qubit, star (g (q, s) (a₂, l)) * star (U₁ a₂ 1)) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun a₂ _ => by rw [hS_ent a₁ a₂]; ring
          rw [hSumA]
          have hL1 : ∑ a₁ : Qubit, g (p, s) (a₁, l) * U₁ a₁ 0 = u_vec s l * U₀ p 0 := by
            have hT : ∀ a₁ : Qubit, g (p, s) (a₁, l) * U₁ a₁ 0 =
                (u_vec s l * U₀ p 0) * (star (U₁ a₁ 0) * U₁ a₁ 0) +
                (v_vec s l * U₀ p 1) * (star (U₁ a₁ 1) * U₁ a₁ 0) := fun a₁ => by
              rw [hg_act p a₁ s l hl]; ring
            simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum, hU1_00, hU1_10]; ring
          have hL2 : ∑ a₂ : Qubit, star (g (q, s) (a₂, l)) * star (U₁ a₂ 1) = star (v_vec s l) * star (U₀ q 1) := by
            have hT : ∀ a₂ : Qubit, star (g (q, s) (a₂, l)) * star (U₁ a₂ 1) =
                (star (u_vec s l) * star (U₀ q 0)) * (U₁ a₂ 0 * star (U₁ a₂ 1)) +
                (star (v_vec s l) * star (U₀ q 1)) * (U₁ a₂ 1 * star (U₁ a₂ 1)) := fun a₂ => by
              rw [hg_act q a₂ s l hl]; simp only [star_add, star_mul, star_star]; ring
            simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum, hU1_01, hU1_11]; ring
          rw [hL1, hL2]; ring
        · simp only [hl, not_false_eq_true, ↓reduceIte, u_vec, zero_mul, zero_add]
          have hns : W_g s l * star (W_g s l) = ((Complex.normSq (W_g s l) : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj]
          simp_rw [hg_inact_s _ _ l hl, star_mul]
          calc ∑ a₁ : Qubit, ∑ a₂ : Qubit, W_g s l * U_inact l p a₁ * S_op a₁ a₂ * (star (U_inact l q a₂) * star (W_g s l))
              = (W_g s l * star (W_g s l)) * ∑ a₁ : Qubit, ∑ a₂ : Qubit,
                  U_inact l p a₁ * S_op a₁ a₂ * star (U_inact l q a₂) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by ring
            _ = ((Complex.normSq (W_g s l) : ℝ) : ℂ) * (U_inact l * S_op * (U_inact l)ᴴ) p q := by
                    rw [hns]; congr 1
                    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
                    rw [Finset.sum_comm]
      simp_rw [hSplitTerm, Finset.sum_add_distrib, ← Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl fun l _ => by by_cases hl : IsActive H l <;> simp [hl]
    -- Show `‖z_act‖ < lam_act` STRICTLY where `lam_act := ∑_{l act} |W_g s l|²`:
    let lam_act : ℝ := ∑ l : BusLabel B, if IsActive H l then Complex.normSq (W_g s l) else 0
    let lam_inact : ℝ := ∑ l : BusLabel B, if ¬ IsActive H l then Complex.normSq (W_g s l) else 0
    have hlam_sum : lam_act + lam_inact = 1 := by
      have h1 := congrFun (congrFun hWgR s) s
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ l : BusLabel B, (W_g s l * star (W_g s l)).re = Complex.normSq (W_g s l) := fun l => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hTot : ∑ l : BusLabel B, Complex.normSq (W_g s l) = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hTot, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => by by_cases hl : IsActive H l <;> simp [hl]
    have hlam_act_pos : 0 < lam_act := by
      have hle := Finset.single_le_sum (f := fun l : BusLabel B => if IsActive H l then Complex.normSq (W_g s l) else 0)
        (fun l _ => by by_cases hl : IsActive H l <;> simp [hl, Complex.normSq_nonneg]) (Finset.mem_univ k)
      have hp : 0 < Complex.normSq (W_g s k) := Complex.normSq_pos.mpr hsk
      simp only [hk, ↓reduceIte] at hle; linarith
    have hu_norm : ∑ l : BusLabel B, Complex.normSq (u_vec s l) = lam_act := by
      refine Finset.sum_congr rfl fun l _ => by by_cases hl : IsActive H l <;> simp [u_vec, hl]
    have hv_norm : ∑ l : BusLabel B, Complex.normSq (v_vec s l) = lam_act := by
      have hC : ∑ l : BusLabel B, star (v_vec s l) * v_vec s l = ∑ l : BusLabel B, star (u_vec s l) * u_vec s l := by
        have hT : ∀ l : BusLabel B, star (v_vec s l) * v_vec s l =
            ∑ m₁ : BusLabel B, ∑ m₂ : BusLabel B, star (u_vec s m₁) * u_vec s m₂ * (star (W_act m₁ l) * W_act m₂ l) := by
          intro l
          by_cases hl : IsActive H l
          · simp only [v_vec, hl, ↓reduceIte, star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ => by ring
          · simp only [v_vec, hl, ↓reduceIte, star_zero, zero_mul]
            symm
            refine Finset.sum_eq_zero fun m₁ _ => Finset.sum_eq_zero fun m₂ _ => ?_
            by_cases hm1 : IsActive H m₁
            · have hm1l : m₁ ≠ l := fun h => hl (h ▸ hm1)
              simp [hWact_def m₁ l, hm1, hl, hm1l]
            · simp [u_vec, hm1]
        simp_rw [hT]
        rw [Finset.sum_comm]
        trans ∑ m₁ : BusLabel B, ∑ m₂ : BusLabel B, star (u_vec s m₁) * u_vec s m₂ *
            (∑ l : BusLabel B, star (W_act m₁ l) * W_act m₂ l)
        · refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m₂ _ => by rw [← Finset.mul_sum]
        · refine Finset.sum_congr rfl fun m₁ _ => ?_
          rw [Finset.sum_eq_single m₁]
          · have hW1 := congrFun (congrFun hWactR m₁) m₁
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hW1
            have hW1' : ∑ l : BusLabel B, star (W_act m₁ l) * W_act m₁ l = 1 := by
              simpa [mul_comm] using hW1
            rw [hW1', mul_one]
          · intro m₂ _ hm2
            have hW0 := congrFun (congrFun hWactR m₂) m₁
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hm2, ↓reduceIte] at hW0
            have hW0' : ∑ l : BusLabel B, star (W_act m₁ l) * W_act m₂ l = 0 := by
              simpa [mul_comm] using hW0
            rw [hW0', mul_zero]
          · intro hm; exact (hm (Finset.mem_univ m₁)).elim
      have hRe := congrArg Complex.re hC
      have hN : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      rw [Complex.re_sum, Complex.re_sum] at hRe
      simp_rw [hN] at hRe
      exact hRe.trans hu_norm
    have hz_lt : ‖z_act‖ < lam_act := by
      have hD_eq : ∑ l : BusLabel B, Complex.normSq (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) =
          lam_act * (lam_act ^ 2 - ‖z_act‖ ^ 2) := by
        have hC : ∑ l : BusLabel B, star (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) *
            (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) =
            ((lam_act * (lam_act ^ 2 - ‖z_act‖ ^ 2) : ℝ) : ℂ) := by
          have hT : ∀ l : BusLabel B,
              star (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) *
                (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) =
              ((lam_act ^ 2 : ℝ) : ℂ) * (star (v_vec s l) * v_vec s l) -
              ((lam_act : ℝ) : ℂ) * star z_act * (star (v_vec s l) * u_vec s l) -
              ((lam_act : ℝ) : ℂ) * z_act * (star (u_vec s l) * v_vec s l) +
              ((‖z_act‖ ^ 2 : ℝ) : ℂ) * (star (u_vec s l) * u_vec s l) := by
            intro l
            have hnsz : z_act * star z_act = ((‖z_act‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            rw [← hnsz]
            simp only [star_sub, star_mul, Complex.star_def, Complex.conj_ofReal,
              Complex.ofReal_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
            ring
          simp_rw [hT, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hSumV : ∑ l : BusLabel B, star (v_vec s l) * v_vec s l = ((lam_act : ℝ) : ℂ) := by
            have h1 : ∀ l, star (v_vec s l) * v_vec s l = ((Complex.normSq (v_vec s l) : ℝ) : ℂ) := fun l => by
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
            simp_rw [h1, ← Complex.ofReal_sum, hv_norm]
          have hSumU : ∑ l : BusLabel B, star (u_vec s l) * u_vec s l = ((lam_act : ℝ) : ℂ) := by
            have h1 : ∀ l, star (u_vec s l) * u_vec s l = ((Complex.normSq (u_vec s l) : ℝ) : ℂ) := fun l => by
              rw [Complex.star_def, mul_comm, Complex.mul_conj]
            simp_rw [h1, ← Complex.ofReal_sum, hu_norm]
          have hSumVU : ∑ l : BusLabel B, star (v_vec s l) * u_vec s l = z_act := by
            refine Finset.sum_congr rfl fun l _ => mul_comm _ _
          have hSumUV : ∑ l : BusLabel B, star (u_vec s l) * v_vec s l = star z_act := by
            simp only [z_act, star_sum, star_mul, star_star]
            refine Finset.sum_congr rfl fun l _ => mul_comm _ _
          have hnsz : z_act * star z_act = ((‖z_act‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [hSumV, hSumU, hSumVU, hSumUV]
          simp only [Complex.ofReal_mul, Complex.ofReal_sub]
          rw [← hnsz, Complex.ofReal_pow]
          ring
        have hRe := congrArg Complex.re hC
        have hN : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        rw [Complex.re_sum, Complex.ofReal_re] at hRe
        simp_rw [hN] at hRe
        exact hRe
      have hD_pos : 0 < ∑ l : BusLabel B, Complex.normSq (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) := by
        by_contra hLe
        have hD0 : ∑ l : BusLabel B, Complex.normSq (((lam_act : ℝ) : ℂ) * v_vec s l - star z_act * u_vec s l) = 0 :=
          le_antisymm (not_lt.mp hLe) (Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _)
        have hAll0 : ∀ l : BusLabel B, ((lam_act : ℝ) : ℂ) * v_vec s l = star z_act * u_vec s l := fun l =>
          sub_eq_zero.mp (Complex.normSq_eq_zero.mp
            ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hD0 l (Finset.mem_univ l)))
        have hz_eq : ‖z_act‖ = lam_act := by
          have h0 : lam_act * (lam_act ^ 2 - ‖z_act‖ ^ 2) = 0 := hD_eq.symm.trans hD0
          have hsq : lam_act ^ 2 = ‖z_act‖ ^ 2 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hlam_act_pos.ne')
          have hFac : (‖z_act‖ - lam_act) * (‖z_act‖ + lam_act) = 0 := by linarith
          exact sub_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_right (by linarith [norm_nonneg z_act]))
        let μ : ℂ := star z_act / ((lam_act : ℝ) : ℂ)
        have hlam_c : ((lam_act : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hlam_act_pos.ne'
        have hv_eq : ∀ l : BusLabel B, v_vec s l = μ * u_vec s l := fun l => by
          have h1 := hAll0 l
          calc v_vec s l = (((lam_act : ℝ) : ℂ) * v_vec s l) / ((lam_act : ℝ) : ℂ) := by rw [mul_div_cancel_left₀ _ hlam_c]
            _ = (star z_act * u_vec s l) / ((lam_act : ℝ) : ℂ) := by rw [h1]
            _ = μ * u_vec s l := by simp [μ, mul_div_right_comm]
        have hμ_u : star μ * μ = 1 := by
          have hns : star z_act * z_act = ((lam_act * lam_act : ℝ) : ℂ) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_eq, sq]
          simp only [μ, star_div₀, star_star]
          rw [div_mul_div_comm, mul_comm z_act, hns, Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
          exact div_self (mul_ne_zero hlam_c hlam_c)
        -- Pick neighbor `k'` of `k` (`H k k' ≠ 0`): `M s k k' = 0` forces `u_vec s k' = 0`, contradicting `v_vec s k' = μ * u_vec s k'`!
        have ⟨k', hHkk'⟩ := hk
        have hkk' : k ≠ k' := by rintro rfl; exact hHkk' (hd k)
        have hk'A : IsActive H k' := ⟨k, hAdj_symm k k' hHkk'⟩
        have hM0 := hM_diag s k k' hkk'
        rw [hM_act s k k' hk hk'A] at hM0
        change ((p₀ : ℝ) : ℂ) * star (u_vec s k) * u_vec s k' +
          ((p₁ : ℝ) : ℂ) * star (v_vec s k) * v_vec s k' = 0 at hM0
        rw [hv_eq k, hv_eq k', star_mul] at hM0
        have hFac : ((p₀ + p₁ : ℝ) : ℂ) * (star (u_vec s k) * u_vec s k') = 0 := by
          calc ((p₀ + p₁ : ℝ) : ℂ) * (star (u_vec s k) * u_vec s k')
              = ((p₀ : ℝ) : ℂ) * star (u_vec s k) * u_vec s k' +
                ((p₁ : ℝ) : ℂ) * (star μ * μ) * star (u_vec s k) * u_vec s k' := by
                  rw [hμ_u, Complex.ofReal_add]; ring
            _ = 0 := by linear_combination hM0
        have hPsum_ne : ((p₀ + p₁ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (add_pos hp₀_pos hp₁_pos).ne'
        have huk_ne : u_vec s k ≠ 0 := by simpa [u_vec, hk] using hsk
        have huk'0 : u_vec s k' = 0 :=
          (mul_eq_zero.mp ((mul_eq_zero.mp hFac).resolve_left hPsum_ne)).resolve_left (star_ne_zero.mpr huk_ne)
        have hvk'0 : v_vec s k' = 0 := by rw [hv_eq k', huk'0, mul_zero]
        simp only [v_vec, hk'A, ↓reduceIte] at hvk'0
        have hSum2 : ∑ l : BusLabel B, u_vec s l * W_act l k' =
            u_vec s k * W_act k k' + u_vec s k' * W_act k' k' := by
          rw [← Finset.sum_subset (Finset.subset_univ ({k, k'} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair hkk']
          · intro l _ hl
            have hlk : l ≠ k := fun h => hl (by simp [h])
            have hlk' : l ≠ k' := fun h => hl (by simp [h])
            have hHlk' : H l k' = 0 := by
              by_contra h0; exact hlk (hActiveDeg1 k' l k (hAdj_symm l k' h0) (hAdj_symm k k' hHkk'))
            rw [hWact_def l k']
            by_cases hlA : IsActive H l
            · simp [hlA, hk'A, hlk', hHlk']
            · simp [hlA, hk'A, hlk']
        rw [hSum2, huk'0, zero_mul, add_zero, hWact_def k k'] at hvk'0
        simp only [hk, hk'A, and_self, ↓reduceIte, hkk'] at hvk'0
        exact mul_ne_zero huk_ne (mul_ne_zero hc_ne hHkk') hvk'0
      have hPos2 : 0 < lam_act ^ 2 - ‖z_act‖ ^ 2 := pos_of_mul_pos_right (hD_eq ▸ hD_pos) hlam_act_pos.le
      by_contra hGe; push_neg at hGe
      have h1 : 0 ≤ (‖z_act‖ - lam_act) * (‖z_act‖ + lam_act) :=
        mul_nonneg (by linarith) (by linarith [norm_nonneg z_act])
      linarith [sq ‖z_act‖, sq lam_act]
    -- Triangle inequality on `hΦ_eq` gives `1 < lam_act + lam_inact = 1`, contradiction!
    have hTri : frobNorm (alphaDiag gᴴ s S_op) ≤ ‖z_act‖ + lam_inact := by
      rw [hΦ_eq]
      refine (frobNorm_add_le _ _).trans ?_
      rw [frobNorm_smul, hS₀_frob, mul_one]
      have hSumLe : frobNorm (∑ l : BusLabel B, if ¬ IsActive H l then
          ((Complex.normSq (W_g s l) : ℝ) : ℂ) • (U_inact l * S_op * (U_inact l)ᴴ) else 0) ≤ lam_inact := by
        refine (frobNorm_sum_le _ _).trans ?_
        refine Finset.sum_le_sum fun l _ => ?_
        by_cases hl : IsActive H l
        · simp [hl, frobNorm, frobNormSq]
        · simp only [hl, not_false_eq_true, ↓reduceIte, frobNorm_smul, Complex.norm_real,
            Real.norm_of_nonneg (Complex.normSq_nonneg _)]
          have hUl := hUinact l hl
          have hF1 : frobNorm (U_inact l * S_op * (U_inact l)ᴴ) = 1 := by
            have hM : (U_inact l * S_op * (U_inact l)ᴴ) * (U_inact l * S_op * (U_inact l)ᴴ)ᴴ =
                U_inact l * (S_op * S_opᴴ) * (U_inact l)ᴴ := by
              calc _ = U_inact l * S_op * ((U_inact l)ᴴ * U_inact l) * S_opᴴ * (U_inact l)ᴴ := by
                    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
                _ = _ := by rw [hUl.1, Matrix.mul_one]; simp [Matrix.mul_assoc]
            rw [frobNorm, frobNormSq_eq_trace_re, hM, Matrix.trace_mul_cycle, hUl.1, Matrix.one_mul,
              hS_tr, Complex.one_re, Real.sqrt_one]
          rw [hF1, mul_one]
      linarith
    linarith
  -- 4b. By finite unitary counting on `inact`, `W_g s k = 0` whenever `s` is active and `k` is inactive:
  have hWg_act_inact : ∀ (s k : BusLabel B), IsActive H s → ¬ IsActive H k → W_g s k = 0 := by
    have hSum0 : ∑ s : BusLabel B, ∑ k : BusLabel B,
        (if IsActive H s ∧ ¬ IsActive H k then Complex.normSq (W_g s k) else 0) = 0 := by
      have hRow1 : ∀ s : BusLabel B, ∑ k : BusLabel B, Complex.normSq (W_g s k) = 1 := fun s => by
        have h1 := congrFun (congrFun hWgR s) s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ k, (W_g s k * star (W_g s k)).re = Complex.normSq (W_g s k) := fun k => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      have hCol1 : ∀ k : BusLabel B, ∑ s : BusLabel B, Complex.normSq (W_g s k) = 1 := fun k => by
        have h1 := congrFun (congrFun hWgL k) k
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ s, (star (W_g s k) * W_g s k).re = Complex.normSq (W_g s k) := fun s => by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      have hInactRow : ∑ s : BusLabel B, ∑ k : BusLabel B,
          (if ¬ IsActive H s ∧ ¬ IsActive H k then Complex.normSq (W_g s k) else 0) =
          ∑ s : BusLabel B, if ¬ IsActive H s then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun s _ => ?_
        by_cases hs : IsActive H s
        · simp [hs]
        · simp only [hs, not_false_eq_true, true_and, ↓reduceIte]
          rw [← hRow1 s]
          refine Finset.sum_congr rfl fun k _ => ?_
          by_cases hk : IsActive H k
          · simp [hk, hWg_inact_act s k hs hk]
          · simp [hk]
      have hInactCol : ∑ s : BusLabel B, ∑ k : BusLabel B,
          (if ¬ IsActive H k then Complex.normSq (W_g s k) else 0) =
          ∑ k : BusLabel B, if ¬ IsActive H k then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : IsActive H k
        · simp [hk]
        · simp [hk, hCol1 k]
      have hSplit : ∑ s : BusLabel B, ∑ k : BusLabel B,
          (if ¬ IsActive H k then Complex.normSq (W_g s k) else 0) =
          (∑ s : BusLabel B, ∑ k : BusLabel B,
            (if IsActive H s ∧ ¬ IsActive H k then Complex.normSq (W_g s k) else 0)) +
          (∑ s : BusLabel B, ∑ k : BusLabel B,
            (if ¬ IsActive H s ∧ ¬ IsActive H k then Complex.normSq (W_g s k) else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by by_cases hs : IsActive H s <;> by_cases hk : IsActive H k <;> simp [hs, hk]
      linarith
    intro s k hs hk
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Finset.sum_nonneg fun y _ => by
      by_cases h : IsActive H x ∧ ¬ IsActive H y <;> simp [h, Complex.normSq_nonneg])).mp hSum0 s (Finset.mem_univ s)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun y _ => by
      by_cases h : IsActive H s ∧ ¬ IsActive H y <;> simp [h, Complex.normSq_nonneg])).mp h0 k (Finset.mem_univ k)
    simp only [hs, hk, not_false_eq_true, and_self, ↓reduceIte] at h1
    exact Complex.normSq_eq_zero.mp h1
  -- 4c. On inactive rows `s`, `W_g` is strictly monomial (`W_g s k₁ ≠ 0 → W_g s k₂ ≠ 0 → k₁ = k₂`):
  have hWg_inact_mono : ∀ (s k₁ k₂ : BusLabel B), ¬ IsActive H s → W_g s k₁ ≠ 0 → W_g s k₂ ≠ 0 → k₁ = k₂ := by
    intro s k₁ k₂ hs hk₁ hk₂
    by_contra hne12
    have hk₁_in : ¬ IsActive H k₁ := fun ha => hk₁ (hWg_inact_act s k₁ hs ha)
    have hk₂_in : ¬ IsActive H k₂ := fun ha => hk₂ (hWg_inact_act s k₂ hs ha)
    -- `alphaDiag gᴴ s` is `E ↦ Vsᴴ * E * Vs` AND also `E ↦ ∑_{l inact} |W_g s l|² * (U_inact l * E * (U_inact l)ᴴ)`!
    have hH2ss : (H * H) s s = 0 := by
      rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun l _ => ?_
      have hHsl : H s l = 0 := by by_contra h0; exact hs ⟨l, h0⟩
      rw [hHsl, zero_mul]
    obtain ⟨Vs, hVsL, hVsR, hVs⟩ := qmat_unital_star_hom_inner (alphaDiag gᴴ s)
      (alphaDiag_add gᴴ s) (alphaDiag_smul gᴴ s)
      (alphaDiag_one gᴴ (by rw [Matrix.conjTranspose_conjTranspose]; exact hgU.2) s)
      (fun E F => by
        have h1 := alphaDiag_mul_eq ctx hFull H hH hd hne hKern gᴴ hgH s E F
        rw [hH2ss, zero_smul, add_zero] at h1; exact h1)
      (alphaDiag_conjTranspose gᴴ s)
    -- For ANY `E : QMat`, `Vsᴴ * E * Vs = ∑_{l inact} |W_g s l|² * (U_inact l * E * (U_inact l)ᴴ)`:
    have hConv : ∀ E : QMat, Vsᴴ * E * Vs =
        ∑ l : BusLabel B, if ¬ IsActive H l then
          ((Complex.normSq (W_g s l) : ℝ) : ℂ) • (U_inact l * E * (U_inact l)ᴴ) else 0 := by
      intro E
      rw [← hVs E]
      ext p q
      have hG : (gᴴ)ᴴ = g := Matrix.conjTranspose_conjTranspose g
      simp only [alphaDiag, hG, Matrix.sum_apply]
      have hLHS : (g * (E ⊗ₖ (1 : BusMat B)) * gᴴ) (p, s) (q, s) =
          ∑ l : BusLabel B, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
            g (p, s) (a₁, l) * E a₁ a₂ * star (g (q, s) (a₂, l)) := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => ?_
        have hIn : ∀ a₂ : Qubit,
            (∑ x : Qubit, ∑ y : BusLabel B, g (p, s) (x, y) * (E x a₂ * (if y = l then 1 else 0))) =
            ∑ a₁ : Qubit, g (p, s) (a₁, l) * E a₁ a₂ := fun a₂ => by
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single l]
          · simp
          · intro y _ hyl; simp [hyl]
          · intro hm; exact (hm (Finset.mem_univ l)).elim
        simp_rw [hIn, Finset.sum_mul]
        rw [Finset.sum_comm]
      rw [hLHS]
      refine Finset.sum_congr rfl fun l _ => ?_
      by_cases hl : IsActive H l
      · simp only [hl, not_true_eq_false, ↓reduceIte, Matrix.zero_apply]
        have hg0 : ∀ a_q p' : Qubit, g (a_q, s) (p', l) = 0 := fun a_q p' => by
          rw [hg_fac]; simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun m _ => ?_
          by_cases hm : IsActive H m
          · simp [hWg_inact_act s m hs hm]
          · have hml : m ≠ l := fun h => hm (h ▸ hl)
            simp [gateHat, hm, hml]
        refine Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => by simp [hg0]
      · simp only [hl, not_false_eq_true, ↓reduceIte, Matrix.smul_apply, smul_eq_mul]
        have hg_l : ∀ a_q p' : Qubit, g (a_q, s) (p', l) = W_g s l * U_inact l a_q p' := fun a_q p' => by
          rw [hg_fac]; simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single a_q]
          · simp only [↓reduceIte, one_mul]
            rw [Finset.sum_eq_single l]
            · simp [gateHat, hl]
            · intro m _ hml; simp [gateHat, hl, hml]
            · intro hm; exact (hm (Finset.mem_univ l)).elim
          · intro b _ hba; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hba]
          · intro hm; exact (hm (Finset.mem_univ a_q)).elim
        have hns : W_g s l * star (W_g s l) = ((Complex.normSq (W_g s l) : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj]
        simp_rw [hg_l, star_mul]
        calc ∑ a₁ : Qubit, ∑ a₂ : Qubit, W_g s l * U_inact l p a₁ * E a₁ a₂ * (star (U_inact l q a₂) * star (W_g s l))
            = (W_g s l * star (W_g s l)) * ∑ a₁ : Qubit, ∑ a₂ : Qubit,
                U_inact l p a₁ * E a₁ a₂ * star (U_inact l q a₂) := by
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₁ _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a₂ _ => by ring
          _ = ((Complex.normSq (W_g s l) : ℝ) : ℂ) * (U_inact l * E * (U_inact l)ᴴ) p q := by
                  rw [hns]; congr 1
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul]
                  rw [Finset.sum_comm]
    -- Show every `l` with `W_g s l ≠ 0` satisfies `U_inact l * E * (U_inact l)ᴴ = Vsᴴ * E * Vs` for all `E`,
    -- hence `(U_inact k₁)ᴴ * U_inact k₂ = α • 1` (`|α| = 1`), contradicting `M s k₁ k₂ = 0`!
    have hAllConj : ∀ (l : BusLabel B) (E : QMat), ¬ IsActive H l → W_g s l ≠ 0 →
        U_inact l * E * (U_inact l)ᴴ = Vsᴴ * E * Vs := by
      intro l E hl hsl
      -- Compute `Tr((Vsᴴ * E * Vs - U_inact l * E * (U_inact l)ᴴ) * (...)ᴴ)`:
      -- Even simpler: `∑_m w_m * frobNormSq(U_m E U_mᴴ - Vsᴴ E Vs) = 0`!
      have hSumW : ∑ m : BusLabel B, (if ¬ IsActive H m then Complex.normSq (W_g s m) else 0) = 1 := by
        have h1 := congrFun (congrFun hWgR s) s
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ m, (W_g s m * star (W_g s m)).re = Complex.normSq (W_g s m) := fun m => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hTot : ∑ m : BusLabel B, Complex.normSq (W_g s m) = 1 := by simpa [Complex.re_sum, hT] using hRe
        rw [← hTot]
        refine Finset.sum_congr rfl fun m _ => ?_
        by_cases hm : IsActive H m
        · simp [hm, hWg_inact_act s m hs hm]
        · simp [hm]
      have hVar0 : ∑ m : BusLabel B, (if ¬ IsActive H m then
          Complex.normSq (W_g s m) * frobNormSq (U_inact m * E * (U_inact m)ᴴ - Vsᴴ * E * Vs) else 0) = 0 := by
        have hNormU : ∀ U : QMat, Uᴴ * U = 1 → U * Uᴴ = 1 → frobNormSq (U * E * Uᴴ) = frobNormSq E := by
          intro U hUL hUR
          rw [frobNormSq_eq_trace_re, frobNormSq_eq_trace_re]
          have hM : (U * E * Uᴴ) * (U * E * Uᴴ)ᴴ = U * (E * Eᴴ) * Uᴴ := by
            calc _ = U * E * (Uᴴ * U) * Eᴴ * Uᴴ := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = _ := by rw [hUL, Matrix.mul_one]; simp [Matrix.mul_assoc]
          rw [hM, Matrix.trace_mul_cycle, hUL, Matrix.one_mul]
        have hTerm : ∀ m : BusLabel B, (if ¬ IsActive H m then
            Complex.normSq (W_g s m) * frobNormSq (U_inact m * E * (U_inact m)ᴴ - Vsᴴ * E * Vs) else 0) =
            (if ¬ IsActive H m then 2 * Complex.normSq (W_g s m) * frobNormSq E else 0) -
            2 * (((if ¬ IsActive H m then ((Complex.normSq (W_g s m) : ℝ) : ℂ) • (U_inact m * E * (U_inact m)ᴴ) else 0) *
              (Vsᴴ * E * Vs)ᴴ).trace).re := by
          intro m
          by_cases hm : IsActive H m
          · simp [hm, Matrix.trace_zero]
          · simp only [hm, not_false_eq_true, ↓reduceIte]
            have hUm := hUinact m hm
            have hN1 := hNormU (U_inact m) hUm.1 hUm.2
            have hN2 : frobNormSq (Vsᴴ * E * Vs) = frobNormSq E := by
              have hVsH : (Vsᴴ)ᴴ * Vsᴴ = 1 ∧ Vsᴴ * (Vsᴴ)ᴴ = 1 := by simp [hVsL, hVsR]
              simpa using hNormU Vsᴴ hVsH.1 hVsH.2
            have hAdj : ((Vsᴴ * E * Vs) * (U_inact m * E * (U_inact m)ᴴ)ᴴ).trace =
                star ((U_inact m * E * (U_inact m)ᴴ) * (Vsᴴ * E * Vs)ᴴ).trace := by
              rw [← Matrix.trace_conjTranspose]; simp [Matrix.conjTranspose_mul]
            rw [frobNormSq_eq_trace_re, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
              Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_sub, Complex.sub_re, Complex.sub_re, Complex.sub_re,
              ← frobNormSq_eq_trace_re, ← frobNormSq_eq_trace_re, hN1, hN2, hAdj, Complex.star_def, Complex.conj_re]
            simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
              Complex.ofReal_im, zero_mul, sub_zero]
            ring
        simp_rw [hTerm, Finset.sum_sub_distrib]
        have hS1 : ∑ m : BusLabel B, (if ¬ IsActive H m then 2 * Complex.normSq (W_g s m) * frobNormSq E else 0) =
            2 * frobNormSq E := by
          have hT : ∀ m, (if ¬ IsActive H m then 2 * Complex.normSq (W_g s m) * frobNormSq E else 0) =
              (2 * frobNormSq E) * (if ¬ IsActive H m then Complex.normSq (W_g s m) else 0) := fun m => by
            by_cases hm : IsActive H m <;> simp [hm]; ring
          simp_rw [hT, ← Finset.mul_sum, hSumW, mul_one]
        have hS2 : ∑ m : BusLabel B, 2 * (((if ¬ IsActive H m then
            ((Complex.normSq (W_g s m) : ℝ) : ℂ) • (U_inact m * E * (U_inact m)ᴴ) else 0) *
            (Vsᴴ * E * Vs)ᴴ).trace).re = 2 * frobNormSq E := by
          rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, ← hConv E,
            ← frobNormSq_eq_trace_re]
          have hVsH : (Vsᴴ)ᴴ * Vsᴴ = 1 ∧ Vsᴴ * (Vsᴴ)ᴴ = 1 := by simp [hVsL, hVsR]
          have hN2 : frobNormSq (Vsᴴ * E * Vs) = frobNormSq E := by simpa using hNormU Vsᴴ hVsH.1 hVsH.2
          rw [hN2]
        rw [hS1, hS2, sub_self]
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun m _ => by
        by_cases hm : IsActive H m
        · simp [hm]
        · simp only [hm, not_false_eq_true, ↓reduceIte]
          exact mul_nonneg (Complex.normSq_nonneg _) (frobNormSq_nonneg _))).mp hVar0 l (Finset.mem_univ l)
      simp only [hl, not_false_eq_true, ↓reduceIte] at h0
      have hf0 : frobNormSq (U_inact l * E * (U_inact l)ᴴ - Vsᴴ * E * Vs) = 0 :=
        (mul_eq_zero.mp h0).resolve_left (Complex.normSq_pos.mpr hsl).ne'
      have hTr0 : ((U_inact l * E * (U_inact l)ᴴ - Vsᴴ * E * Vs) *
          (U_inact l * E * (U_inact l)ᴴ - Vsᴴ * E * Vs)ᴴ).trace = 0 := by
        rw [trace_mul_conjTranspose_eq_sum_normSq]
        exact_mod_cast hf0
      exact sub_eq_zero.mp (eq_zero_of_trace_mul_conjTranspose_eq_zero _ hTr0)
    -- Hence `Q := (U_inact k₁)ᴴ * U_inact k₂` commutes with all `E : QMat`, so `Q = α • 1` with `α ≠ 0`!
    let Q12 : QMat := (U_inact k₁)ᴴ * U_inact k₂
    have hUk1 := hUinact k₁ hk₁_in
    have hUk2 := hUinact k₂ hk₂_in
    have hQ12_comm : ∀ E : QMat, Q12 * E = E * Q12 := by
      intro E
      have h1 : U_inact k₁ * E * (U_inact k₁)ᴴ = U_inact k₂ * E * (U_inact k₂)ᴴ :=
        (hAllConj k₁ E hk₁_in hk₁).trans (hAllConj k₂ E hk₂_in hk₂).symm
      calc Q12 * E = (U_inact k₁)ᴴ * (U_inact k₂ * E * (U_inact k₂)ᴴ) * U_inact k₂ := by
            simp only [Q12, Matrix.mul_assoc, hUk2.1, Matrix.mul_one]
        _ = (U_inact k₁)ᴴ * (U_inact k₁ * E * (U_inact k₁)ᴴ) * U_inact k₂ := by rw [← h1]
        _ = ((U_inact k₁)ᴴ * U_inact k₁) * E * ((U_inact k₁)ᴴ * U_inact k₂) := by simp only [Matrix.mul_assoc]
        _ = E * Q12 := by rw [hUk1.1, Matrix.one_mul]
    -- `Q12` commutes with `E00, E01, E10`, so `Q12 = Q12 0 0 • 1`:
    let α : ℂ := Q12 0 0
    have hQ12_sc : Q12 = α • (1 : QMat) := by
      have h01 := congrFun (congrFun (hQ12_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 0) 1
      have h11 := congrFun (congrFun (hQ12_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 1) 1
      have h00 := congrFun (congrFun (hQ12_comm (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0)) 0) 0
      simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01 h11 h00
      simp at h01 h11 h00
      ext i j; fin_cases i <;> fin_cases j <;> simp [α, h01, h11, h00]
    have hα_ne : α ≠ 0 := by
      intro h0
      have hUnit : Q12ᴴ * Q12 = 1 := by
        calc Q12ᴴ * Q12 = (U_inact k₂)ᴴ * (U_inact k₁ * (U_inact k₁)ᴴ) * U_inact k₂ := by
              simp [Q12, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          _ = 1 := by rw [hUk1.2, Matrix.mul_one, hUk2.1]
      rw [hQ12_sc, h0, zero_smul, Matrix.conjTranspose_zero, Matrix.zero_mul] at hUnit
      exact zero_ne_one (congrFun (congrFun hUnit 0) 0)
    -- Compute `M s k₁ k₂ = star (W_g s k₁) * W_g s k₂ * α = 0`, contradicting `hk₁, hk₂, hα_ne`!
    have hM0 := hM_diag s k₁ k₂ hne12
    have hg_in : ∀ (a_q p : Qubit) (l : BusLabel B), ¬ IsActive H l →
        g (a_q, s) (p, l) = W_g s l * U_inact l a_q p := fun a_q p l hl => by
      rw [hg_fac]; simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single a_q]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single l]
        · simp [gateHat, hl]
        · intro m _ hml; simp [gateHat, hl, hml]
        · intro hm; exact (hm (Finset.mem_univ l)).elim
      · intro b _ hba; refine Finset.sum_eq_zero fun m _ => by simp [Ne.symm hba]
      · intro hm; exact (hm (Finset.mem_univ a_q)).elim
    have hTr1 : ∑ p : Qubit, marginalA ctx.ω.matrix p p = 1 := by
      have h1 := ctx.ω.trace_one
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
      exact h1
    have hMval : M s k₁ k₂ = star (W_g s k₁) * W_g s k₂ * α := by
      simp only [M, compressedEffect_localLiftA_apply, hg_in _ _ k₁ hk₁_in, hg_in _ _ k₂ hk₂_in, star_mul]
      calc ∑ a_q : Qubit, ∑ p : Qubit, ∑ q : Qubit,
              marginalA ctx.ω.matrix p q * (star (U_inact k₁ a_q q) * star (W_g s k₁)) *
              (W_g s k₂ * U_inact k₂ a_q p)
          = star (W_g s k₁) * W_g s k₂ * ∑ p : Qubit, ∑ q : Qubit,
              marginalA ctx.ω.matrix p q * Q12 q p := by
                rw [Finset.mul_sum]
                trans ∑ p : Qubit, ∑ q : Qubit, ∑ a_q : Qubit,
                    marginalA ctx.ω.matrix p q * (star (U_inact k₁ a_q q) * star (W_g s k₁)) *
                    (W_g s k₂ * U_inact k₂ a_q p)
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                · refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                  simp only [Q12, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a_q _ => by ring
        _ = star (W_g s k₁) * W_g s k₂ * α := by
                rw [hQ12_sc]
                have hS : ∑ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (α • (1 : QMat)) q p = α := by
                  have hIn : ∀ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (α • (1 : QMat)) q p =
                      marginalA ctx.ω.matrix p p * α := fun p => by
                    rw [Finset.sum_eq_single p]
                    · simp
                    · intro q _ hqp; simp [hqp]
                    · intro hm; exact (hm (Finset.mem_univ p)).elim
                  simp_rw [hIn, ← Finset.sum_mul, hTr1, one_mul]
                rw [hS]
    change M s k₁ k₂ = 0 at hM0
    rw [hMval] at hM0
    exact mul_ne_zero (mul_ne_zero (star_ne_zero.mpr hk₁) hk₂) hα_ne hM0
  -- 4d. Combine 4a, 4b, 4c, and `hAtMost2`: EVERY row `r` of `W_g` is supported in a SINGLE `H`-block!
  have hWg_row_block : ∀ (r i j : BusLabel B), W_g r i ≠ 0 → W_g r j ≠ 0 → SameHBlock H i j := by
    intro r i j hri hrj
    by_cases hr : IsActive H r
    · have hi : IsActive H i := by by_contra hni; exact hri (hWg_act_inact r i hr hni)
      have hj : IsActive H j := by by_contra hnj; exact hrj (hWg_act_inact r j hr hnj)
      by_cases hij : i = j
      · exact Or.inl hij
      · right; by_contra hHij0
        have ⟨i', hHii'⟩ := hi
        have hii' : i ≠ i' := by rintro rfl; exact hHii' (hd i)
        have hi'j : i' ≠ j := fun h => (h ▸ hHii') hHij0
        have hi'A : IsActive H i' := ⟨i, hAdj_symm i i' hHii'⟩
        have hNz_i' : u_vec r i' ≠ 0 ∨ v_vec r i' ≠ 0 := by
          by_cases hu : u_vec r i' = 0
          · right
            simp only [v_vec, hi'A, ↓reduceIte]
            have hSum2 : ∑ k : BusLabel B, u_vec r k * W_act k i' =
                u_vec r i * W_act i i' + u_vec r i' * W_act i' i' := by
              rw [← Finset.sum_subset (Finset.subset_univ ({i, i'} : Finset (BusLabel B)))]
              · rw [Finset.sum_pair hii']
              · intro k _ hk
                have hki : k ≠ i := fun h => hk (by simp [h])
                have hki' : k ≠ i' := fun h => hk (by simp [h])
                have hHki' : H k i' = 0 := by
                  by_contra h0; exact hki (hActiveDeg1 i' k i (hAdj_symm k i' h0) (hAdj_symm i i' hHii'))
                rw [hWact_def k i']
                by_cases hkA : IsActive H k
                · simp [hkA, hi'A, hki', hHki']
                · simp [hkA, hi'A, hki']
            rw [hSum2, hu, zero_mul, add_zero, hWact_def i i']
            simp only [hi, hi'A, ↓reduceIte, hii', u_vec]
            exact mul_ne_zero hri (mul_ne_zero hc_ne hHii')
          · exact Or.inl hu
        exact hAtMost2 r i i' j hi hi'A hj hii' hij hi'j
          (Or.inl (by simpa [u_vec, hi] using hri)) hNz_i' (Or.inl (by simpa [u_vec, hj] using hrj))
    · exact Or.inl (hWg_inact_mono r i j hr hri hrj)
  -- 4e. Prove `∃ E₀, alphaOff H gᴴ E₀ ≠ 0`:
  have hC_adj_ne : ∃ E₀ : QMat, alphaOff H gᴴ E₀ ≠ 0 := by
    by_contra hAll0; push_neg at hAll0
    obtain ⟨W', V', hW'L, _, hV'U, hgH_fac⟩ :=
      singleGate_normalForm_C_zero ctx hFull H hH hd hne hKern gᴴ hgH hAll0
    -- `g = diag(V'ᴴ) * (1 ⊗ W'ᴴ)`, so `M r i j = star (W'ᴴ r i) * W'ᴴ r j`:
    have hg_eq : ∀ (a_q p : Qubit) (r i : BusLabel B), g (a_q, r) (p, i) = star (W' i r) * (V' r)ᴴ a_q p := by
      intro a_q p r i
      calc g (a_q, r) (p, i) = star (gᴴ (p, i) (a_q, r)) := by simp [Matrix.conjTranspose_apply]
        _ = star (W' i r * V' r p a_q) := by rw [hgH_fac]
        _ = star (W' i r) * (V' r)ᴴ a_q p := by simp [star_mul, Matrix.conjTranspose_apply, mul_comm]
    have hTr1 : ∑ p : Qubit, marginalA ctx.ω.matrix p p = 1 := by
      have h1 := ctx.ω.trace_one
      simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
      exact h1
    have hM_rank1 : ∀ r i j : BusLabel B, M r i j = W' i r * star (W' j r) := by
      intro r i j
      simp only [M, compressedEffect_localLiftA_apply, hg_eq, star_mul, star_star]
      calc ∑ a_q : Qubit, ∑ p : Qubit, ∑ q : Qubit,
              marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' i r) * (star (W' j r) * (V' r)ᴴ a_q p)
          = W' i r * star (W' j r) * ∑ p : Qubit, ∑ q : Qubit,
              marginalA ctx.ω.matrix p q * ((V' r) * (V' r)ᴴ) q p := by
                rw [Finset.mul_sum]
                trans ∑ p : Qubit, ∑ q : Qubit, ∑ a_q : Qubit,
                    marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' i r) * (star (W' j r) * (V' r)ᴴ a_q p)
                · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                · refine Finset.sum_congr rfl fun p _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun a_q _ => by ring
        _ = W' i r * star (W' j r) := by
                rw [(hV'U r).2]
                have hS : ∑ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p = 1 := by
                  have hIn : ∀ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p =
                      marginalA ctx.ω.matrix p p := fun p => by
                    rw [Finset.sum_eq_single p]
                    · simp
                    · intro q _ hqp; simp [hqp]
                    · intro hm; exact (hm (Finset.mem_univ p)).elim
                  simp_rw [hIn]; exact hTr1
                rw [hS, mul_one]
    -- Since `M r` is diagonal (`hM_diag`), `W'` has at most one nonzero entry per column, so `gᴴ (E ⊗ 1) g` is bus-diagonal!
    have hW'_mono : ∀ r i j : BusLabel B, i ≠ j → W' i r * star (W' j r) = 0 := fun r i j hij => by
      rw [← hM_rank1 r i j]; exact hM_diag r i j hij
    obtain ⟨E₀, hE₀⟩ := hCne
    apply hE₀
    have hDiagA : ∀ (p q : Qubit) (i j : BusLabel B), i ≠ j → (gᴴ * (E₀ ⊗ₖ (1 : BusMat B)) * g) (p, i) (q, j) = 0 := by
      intro p q i j hij
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun r _ => ?_
      have hIn : (∑ x : Qubit, ∑ y : BusLabel B, star (g (x, y) (p, i)) * (E₀ x a₂ * (if y = r then 1 else 0))) =
          ∑ a₁ : Qubit, star (g (a₁, r) (p, i)) * E₀ a₁ a₂ := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single r]
        · simp
        · intro y _ hyr; simp [hyr]
        · intro hm; exact (hm (Finset.mem_univ r)).elim
      rw [hIn, Finset.sum_mul]
      refine Finset.sum_eq_zero fun a₁ _ => ?_
      rw [hg_eq a₁ p r i, hg_eq a₂ q r j, star_mul, star_star]
      have h0 := hW'_mono r i j hij
      calc star ((V' r)ᴴ a₁ p) * W' i r * E₀ a₁ a₂ * (star (W' j r) * (V' r)ᴴ a₂ q)
          = (W' i r * star (W' j r)) * (star ((V' r)ᴴ a₁ p) * E₀ a₁ a₂ * (V' r)ᴴ a₂ q) := by ring
        _ = 0 := by rw [h0, zero_mul]
    obtain ⟨i₀, j₀, hHi₀j₀⟩ : ∃ i j, H i j ≠ 0 := by
      by_contra h; push_neg at h; apply hne; ext i j; exact h i j
    have hij₀ : i₀ ≠ j₀ := by rintro rfl; exact hHi₀j₀ (hd i₀)
    ext p q
    have hDec := alpha_entry_decomp ctx hFull H hH hd hne hKern g hg E₀ p q i₀ j₀
    rw [hDiagA p q i₀ j₀ hij₀] at hDec
    simp only [hij₀, ↓reduceIte] at hDec
    exact (mul_eq_zero.mp hDec.symm).resolve_right hHi₀j₀
  -- 4f. Deduce `PreservesHBlocks H (localLiftA g)` from `hWg_row_block` + `hC_adj_ne`!
  have hSameEquiv_trans : ∀ x y z : BusLabel B, SameHBlock H x y → SameHBlock H y z → SameHBlock H x z := by
    intro x y z hxy hyz
    rcases hxy with rfl | hxy
    · exact hyz
    · rcases hyz with rfl | hyz
      · exact Or.inr hxy
      · exact Or.inl (hActiveDeg1 y x z (hAdj_symm x y hxy) hyz)
  have hSameEquiv_symm : ∀ x y : BusLabel B, SameHBlock H x y → SameHBlock H y x := by
    intro x y hxy
    rcases hxy with rfl | hxy
    · exact Or.inl rfl
    · exact Or.inr (hAdj_symm x y hxy)
  have hGateHat_block : ∀ (a₁ a₂ : Qubit) (k i : BusLabel B),
      gateHat H U₀ U₁ W_act U_inact (a₁, k) (a₂, i) ≠ 0 → SameHBlock H k i := by
    intro a₁ a₂ k i hne0
    by_cases hki : k = i
    · exact Or.inl hki
    · right
      by_contra hHki0
      apply hne0
      simp only [gateHat, hki, ↓reduceIte, zero_add]
      by_cases hk : IsActive H k
      · by_cases hi : IsActive H i
        · simp [hk, hi, hWact_def k i, hki, hHki0]
        · simp [hk, hi]
      · simp [hk]
  have hG_entry_same : ∀ (a₁ a₂ : Qubit) (r i : BusLabel B), g (a₁, r) (a₂, i) ≠ 0 →
      ∃ k : BusLabel B, W_g r k ≠ 0 ∧ SameHBlock H k i := by
    intro a₁ a₂ r i hne0
    rw [hg_fac] at hne0
    by_contra hNone; push_neg at hNone
    apply hne0
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun k _ => ?_
    by_cases hba : a₁ = b
    · subst hba
      by_cases hW : W_g r k = 0
      · simp [hW]
      · have hgh0 : gateHat H U₀ U₁ W_act U_inact (a₁, k) (a₂, i) = 0 := by
          by_contra hnz; exact hNone k hW (hGateHat_block a₁ a₂ k i hnz)
        simp [hgh0]
    · simp [hba]
  -- Show if `H r₁ r₂ ≠ 0`, `∃ k₁ k₂, W_g r₁ k₁ ≠ 0 ∧ W_g r₂ k₂ ≠ 0 ∧ SameHBlock H k₁ k₂`:
  have hWg_edge_same : ∀ r₁ r₂ : BusLabel B, H r₁ r₂ ≠ 0 →
      ∃ k₁ k₂ : BusLabel B, W_g r₁ k₁ ≠ 0 ∧ W_g r₂ k₂ ≠ 0 ∧ SameHBlock H k₁ k₂ := by
    intro r₁ r₂ hHr12
    have hr12 : r₁ ≠ r₂ := by rintro rfl; exact hHr12 (hd r₁)
    obtain ⟨E₀, hE₀⟩ := hC_adj_ne
    obtain ⟨p₀, q₀, hpq₀⟩ : ∃ p q : Qubit, alphaOff H gᴴ E₀ p q ≠ 0 := by
      by_contra h; push_neg at h; apply hE₀; ext p q; exact h p q
    have hNZ : (g * (E₀ ⊗ₖ (1 : BusMat B)) * gᴴ) (p₀, r₁) (q₀, r₂) ≠ 0 := by
      have hDec := alpha_entry_decomp ctx hFull H hH hd hne hKern gᴴ hgH E₀ p₀ q₀ r₁ r₂
      rw [Matrix.conjTranspose_conjTranspose] at hDec
      simp only [hr12, ↓reduceIte] at hDec
      rw [hDec]
      exact mul_ne_zero hpq₀ hHr12
    by_contra hNone; push_neg at hNone
    apply hNZ
    have hLHS : (g * (E₀ ⊗ₖ (1 : BusMat B)) * gᴴ) (p₀, r₁) (q₀, r₂) =
        ∑ i : BusLabel B, ∑ a₁ : Qubit, ∑ a₂ : Qubit,
          g (p₀, r₁) (a₁, i) * E₀ a₁ a₂ * star (g (q₀, r₂) (a₂, i)) := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hIn : ∀ a₂ : Qubit,
          (∑ x : Qubit, ∑ y : BusLabel B, g (p₀, r₁) (x, y) * (E₀ x a₂ * (if y = i then 1 else 0))) =
          ∑ a₁ : Qubit, g (p₀, r₁) (a₁, i) * E₀ a₁ a₂ := fun a₂ => by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single i]
        · simp
        · intro y _ hyi; simp [hyi]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      simp_rw [hIn, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hLHS]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun a₁ _ => Finset.sum_eq_zero fun a₂ _ => ?_
    by_cases hg1 : g (p₀, r₁) (a₁, i) = 0
    · simp [hg1]
    · by_cases hg2 : g (q₀, r₂) (a₂, i) = 0
      · simp [hg2]
      · obtain ⟨k₁, hWk1, hSk1⟩ := hG_entry_same p₀ a₁ r₁ i hg1
        obtain ⟨k₂, hWk2, hSk2⟩ := hG_entry_same q₀ a₂ r₂ i hg2
        exact (hNone k₁ k₂ hWk1 hWk2 (hSameEquiv_trans k₁ i k₂ hSk1 (hSameEquiv_symm k₂ i hSk2))).elim
  have hPres : PreservesHBlocks H (localLiftA g) := by
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    have hg1 : g (a₁, r₁) (a₂, i₁) ≠ 0 := by
      intro h0; apply h1; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
    have hg2 : g (a₃, r₂) (a₄, i₂) ≠ 0 := by
      intro h0; apply h2; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
    obtain ⟨k₁, hWk1, hSk1⟩ := hG_entry_same a₁ a₂ r₁ i₁ hg1
    obtain ⟨k₂, hWk2, hSk2⟩ := hG_entry_same a₃ a₄ r₂ i₂ hg2
    rcases hSr with rfl | hHr12
    · exact hSameEquiv_trans i₁ k₁ i₂ (hSameEquiv_symm k₁ i₁ hSk1)
        (hSameEquiv_trans k₁ k₂ i₂ (hWg_row_block r₁ k₁ k₂ hWk1 hWk2) hSk2)
    · obtain ⟨m₁, m₂, hWm1, hWm2, hSm12⟩ := hWg_edge_same r₁ r₂ hHr12
      exact hSameEquiv_trans i₁ k₁ i₂ (hSameEquiv_symm k₁ i₁ hSk1)
        (hSameEquiv_trans k₁ m₁ i₂ (hWg_row_block r₁ k₁ m₁ hWk1 hWm1)
          (hSameEquiv_trans m₁ m₂ i₂ hSm12
            (hSameEquiv_trans m₂ k₂ i₂ (hWg_row_block r₂ m₂ k₂ hWm2 hWk2) hSk2)))
  exact ⟨hPres, hC_adj_ne⟩

/-- **Theorem C + Isolated-Edge Block Preservation (`popA_diag_and_blocks_of_C_ne_zero`):**
When `¬ IsSingleEdge H` and `localLiftA g ∈ ctx.G` has `alphaOff H g ≠ 0`:
1. Every active vertex has degree `1` (`∀ x y z, H x y ≠ 0 → H x z ≠ 0 → y = z`),
2. `PreservesHBlocks H (localLiftA g)`, and
3. `∃ E₀, alphaOff H gᴴ E₀ ≠ 0`. -/
lemma popA_diag_and_blocks_of_C_ne_zero (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G)
    (hCne : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0) :
    (∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z) ∧
    PreservesHBlocks H (localLiftA g) ∧
    (∃ E₀ : QMat, alphaOff H gᴴ E₀ ≠ 0) := by
  obtain ⟨D⟩ := exists_gateCNeSetup ctx hFull H hH hd hne hKern g hg hCne
  have hDiag := popA_diag_step1 ctx H hH hd hne hKern hNotSE g hg D
  have hDeg1 := activeDegOne_step2 ctx H hH hd g D hDiag
  have hStep3 := preservesHBlocks_step3 ctx hFull H hH hd hne hKern g hg hCne D hDiag hDeg1
  exact ⟨hDeg1, hStep3.1, hStep3.2⟩

/-- **Monomial Normal Form (`C_{gᴴ} = 0` on `¬ IsSingleEdge H`):**
If `¬ IsSingleEdge H` and `alphaOff H gᴴ = 0` (with `localLiftA g ∈ ctx.G` and `localLiftA gᴴ ∈ ctx.G`),
then `localLiftA g` is strictly bus-monomial (`PreservesDiag (localLiftA g)`) and each bus row `r`
has a unique column `π r` with a product-unitary `2 × 2` Alice block `A_r ⊗ 1`. -/
lemma preservesDiag_and_prod_of_C_zero_adj (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNotSE : ¬ IsSingleEdge H)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgH : localLiftA gᴴ ∈ ctx.G)
    (hC0_adj : ∀ E : QMat, alphaOff H gᴴ E = 0) :
    PreservesDiag (localLiftA g) ∧
    ∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
      (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧
      (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
      ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
        localLiftA g ((a₁, b₁), r) ((a₂, b₂), i) =
          if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0 := by
  obtain ⟨W', V', hW'L, hW'R, hV'U, hgH_fac⟩ :=
    singleGate_normalForm_C_zero ctx hFull H hH hd hne hKern gᴴ hgH hC0_adj
  have hg_eq : ∀ (a_q p : Qubit) (r i : BusLabel B), g (a_q, r) (p, i) = star (W' i r) * (V' r)ᴴ a_q p := by
    intro a_q p r i
    calc g (a_q, r) (p, i) = star (gᴴ (p, i) (a_q, r)) := by simp [Matrix.conjTranspose_apply]
      _ = star (W' i r * V' r p a_q) := by rw [hgH_fac]
      _ = star (W' i r) * (V' r)ᴴ a_q p := by simp [star_mul, Matrix.conjTranspose_apply, mul_comm]
  have hTr1 : ∑ p : Qubit, marginalA ctx.ω.matrix p p = 1 := by
    have h1 := ctx.ω.trace_one
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1
    exact h1
  have hM_rank1 : ∀ r j i : BusLabel B,
      compressedEffect ctx.ω.matrix (localLiftA g) r j i = star (W'ᴴ r j) * W'ᴴ r i := by
    intro r j i
    simp only [compressedEffect_localLiftA_apply, hg_eq, star_mul, star_star]
    have hRHS : star (W'ᴴ r j) * W'ᴴ r i = W' j r * star (W' i r) := by
      simp [Matrix.conjTranspose_apply]
    rw [hRHS]
    calc ∑ a_q : Qubit, ∑ p : Qubit, ∑ q : Qubit,
            marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' j r) * (star (W' i r) * (V' r)ᴴ a_q p)
        = W' j r * star (W' i r) * ∑ p : Qubit, ∑ q : Qubit,
            marginalA ctx.ω.matrix p q * ((V' r) * (V' r)ᴴ) q p := by
              rw [Finset.mul_sum]
              trans ∑ p : Qubit, ∑ q : Qubit, ∑ a_q : Qubit,
                  marginalA ctx.ω.matrix p q * (star ((V' r)ᴴ a_q q) * W' j r) * (star (W' i r) * (V' r)ᴴ a_q p)
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · refine Finset.sum_congr rfl fun p _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, star_star, Finset.mul_sum]
                refine Finset.sum_congr rfl fun a_q _ => by ring
      _ = W' j r * star (W' i r) := by
              rw [(hV'U r).2]
              have hS : ∑ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p = 1 := by
                have hIn : ∀ p : Qubit, ∑ q : Qubit, marginalA ctx.ω.matrix p q * (1 : QMat) q p =
                    marginalA ctx.ω.matrix p p := fun p => by
                  rw [Finset.sum_eq_single p]
                  · simp
                  · intro q _ hqp; simp [hqp]
                  · intro hm; exact (hm (Finset.mem_univ p)).elim
                simp_rw [hIn]; exact hTr1
              rw [hS, mul_one]
  have hRowSH : ∀ r : BusLabel B, InSH H (fun j i => star (W'ᴴ r j) * W'ᴴ r i) := fun r => by
    have hEq : (fun j i => star (W'ᴴ r j) * W'ᴴ r i) = compressedEffect ctx.ω.matrix (localLiftA g) r := by
      ext j i; exact (hM_rank1 r j i).symm
    rw [hEq]
    exact compressedEffect_localLiftA_inSH ctx H hH hd hne hKern g hg r
  have hW'H_L : (W'ᴴ)ᴴ * W'ᴴ = 1 := by rw [Matrix.conjTranspose_conjTranspose]; exact hW'R
  have hMono := orthonormal_basis_inSH_monomial_of_not_singleEdge H hH hd hNotSE W'ᴴ hW'H_L hRowSH
  have hW_row : ∀ r i₁ i₂ : BusLabel B, W' i₁ r ≠ 0 → W' i₂ r ≠ 0 → i₁ = i₂ := by
    intro r i₁ i₂ h1 h2
    by_contra hne12
    have h0 := hMono r i₁ i₂ hne12
    simp only [Matrix.conjTranspose_apply, star_star] at h0
    exact mul_ne_zero h1 (star_ne_zero.mpr h2) h0
  refine ⟨?_, ?_⟩
  · intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r i₁ i₂ h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    have hW1 : W' i₁ r ≠ 0 := by
      intro h0; apply h1; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hg_eq, h0]
    have hW2 : W' i₂ r ≠ 0 := by
      intro h0; apply h2; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hg_eq, h0]
    exact hW_row r i₁ i₂ hW1 hW2
  · intro r
    obtain ⟨π_r, hπ⟩ : ∃ i : BusLabel B, W' i r ≠ 0 := by
      by_contra h; push_neg at h
      have h1 := congrFun (congrFun hW'L r) r
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at h1
    have hZero : ∀ i : BusLabel B, i ≠ π_r → W' i r = 0 := fun i hi => by
      by_contra h0; exact hi (hW_row r i π_r h0 hπ)
    have hNorm1 : star (W' π_r r) * W' π_r r = 1 := by
      have h1 := congrFun (congrFun hW'L r) r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single π_r] at h1
      · exact h1
      · intro i _ hi; simp [hZero i hi]
      · intro hm; exact (hm (Finset.mem_univ π_r)).elim
    let A_r : QMat := star (W' π_r r) • (V' r)ᴴ
    have hArU : A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1 := by
      constructor
      · calc A_rᴴ * A_r = (W' π_r r • V' r) * (star (W' π_r r) • (V' r)ᴴ) := by
              simp [A_r, Matrix.conjTranspose_smul]
          _ = (star (W' π_r r) * W' π_r r) • (V' r * (V' r)ᴴ) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm]
          _ = 1 := by rw [hNorm1, (hV'U r).2, one_smul]
      · calc A_r * A_rᴴ = (star (W' π_r r) • (V' r)ᴴ) * (W' π_r r • V' r) := by
              simp [A_r, Matrix.conjTranspose_smul]
          _ = (star (W' π_r r) * W' π_r r) • ((V' r)ᴴ * V' r) := by
              rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [hNorm1, (hV'U r).1, one_smul]
    refine ⟨π_r, A_r, (1 : QMat), hArU, ⟨by simp, by simp⟩, ?_⟩
    intro a₁ b₁ a₂ b₂ i
    simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, hg_eq, Matrix.one_apply, A_r,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hi : i = π_r
    · subst hi; by_cases hb : b₁ = b₂ <;> simp [hb]
    · simp [hi, hZero i hi]

/-- **Compatibility of Monomial Letters with `C_{g₀} ≠ 0`:**
If `localLiftA g₀ ∈ ctx.G` has `alphaOff H g₀ ≠ 0`, then EVERY unitary bus-monomial product gate
`M ∈ ctx.G` (covering BOTH `.siteA` and `.siteB` monomial letters!) MUST preserve `H`-blocks
(`PreservesHBlocks H M`). -/
lemma monomial_preservesHBlocks_of_exists_C_ne_zero (ctx : QuantumContext B)
    (hFull : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G)
    (hCne₀ : ∃ E₀ : QMat, alphaOff H g₀ E₀ ≠ 0)
    (M : Gate B) (hM : M ∈ ctx.G) (hMU : Mᴴ * M = 1 ∧ M * Mᴴ = 1)
    (hProd : ∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
      (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧
      (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
      ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
        M ((a₁, b₁), r) ((a₂, b₂), i) =
          if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0) :
    PreservesHBlocks H M := by
  obtain ⟨D⟩ := exists_gateCNeSetup ctx hFull H hH hd hne hKern g₀ hg₀ hCne₀
  intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
  obtain ⟨π₁, A₁, C₁, hA₁U, hC₁U, hM1⟩ := hProd r₁
  obtain ⟨π₂, A₂, C₂, hA₂U, hC₂U, hM2⟩ := hProd r₂
  have hi₁ : i₁ = π₁ := by by_contra hne1; apply h1; rw [hM1]; simp [hne1]
  have hi₂ : i₂ = π₂ := by by_contra hne2; apply h2; rw [hM2]; simp [hne2]
  subst i₁; subst i₂
  rcases hSr with rfl | hHr12
  · have hEq : π₁ = π₂ := by
      have h1' := hM1 a₁ b₁ a₂ b₂ π₁; simp at h1'
      have h2' := hM2 a₁ b₁ a₂ b₂ π₁
      by_contra hne12
      simp [hne12] at h2'
      exact h1 (h1'.symm ▸ h2')
    exact Or.inl hEq
  · right
    have hr12 : r₁ ≠ r₂ := by rintro rfl; exact hHr12 (hd r₁)
    have hπ12 : π₁ ≠ π₂ := by
      rintro rfl
      have hOrth : ∀ (a₁' b₁' a₂' b₂' : Qubit),
          (A₁ * A₂ᴴ) a₁' a₂' * (C₁ * C₂ᴴ) b₁' b₂' = 0 := fun a₁' b₁' a₂' b₂' => by
        have hU0 := congrFun (congrFun hMU.2 ((a₁', b₁'), r₁)) ((a₂', b₂'), r₂)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          hr12, and_false, ↓reduceIte,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hU0
        have hSum : ∑ x : Qubit, ∑ y : Qubit, ∑ i : BusLabel B,
            M ((a₁', b₁'), r₁) ((x, y), i) * star (M ((a₂', b₂'), r₂) ((x, y), i)) =
            (A₁ * A₂ᴴ) a₁' a₂' * (C₁ * C₂ᴴ) b₁' b₂' := by
          simp_rw [hM1, hM2]
          trans ∑ x : Qubit, ∑ y : Qubit, (A₁ a₁' x * C₁ b₁' y) * star (A₂ a₂' x * C₂ b₂' y)
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
            rw [Finset.sum_eq_single π₁]
            · simp
            · intro i _ hi; simp [hi]
            · intro hm; exact (hm (Finset.mem_univ π₁)).elim
          · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
        rw [hSum] at hU0; exact hU0
      -- Since `A₁ * A₂ᴴ` and `C₁ * C₂ᴴ` are unitary, neither is zero:
      have hA_ne : ∃ p q : Qubit, (A₁ * A₂ᴴ) p q ≠ 0 := by
        by_contra h; push_neg at h
        have hZ : A₁ * A₂ᴴ = 0 := by ext p q; exact h p q
        have h1 : (A₁ * A₂ᴴ) * (A₂ * A₁ᴴ) = 1 := by
          calc _ = A₁ * (A₂ᴴ * A₂) * A₁ᴴ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hA₂U.1, Matrix.mul_one, hA₁U.2]
        rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
      have hC_ne : ∃ p q : Qubit, (C₁ * C₂ᴴ) p q ≠ 0 := by
        by_contra h; push_neg at h
        have hZ : C₁ * C₂ᴴ = 0 := by ext p q; exact h p q
        have h1 : (C₁ * C₂ᴴ) * (C₂ * C₁ᴴ) = 1 := by
          calc _ = C₁ * (C₂ᴴ * C₂) * C₁ᴴ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hC₂U.1, Matrix.mul_one, hC₁U.2]
        rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
      obtain ⟨p₁, q₁, hApq⟩ := hA_ne
      obtain ⟨p₂, q₂, hCpq⟩ := hC_ne
      exact mul_ne_zero hApq hCpq (hOrth p₁ p₂ q₁ q₂)
    by_contra hHπ0
    -- Build `X := Matrix.single π₁ π₂ 1 ∈ InQuantumShadowKernel ctx.ω.matrix ctx.T`:
    let X : BusMat B := Matrix.single π₁ π₂ (1 : ℂ)
    have hX_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
      rw [hKern]
      refine ⟨fun i => by
        simp only [X, Matrix.single, Matrix.of_apply]
        split_ifs with h
        · exact (hπ12 (h.1.trans h.2.symm)).elim
        · rfl, ?_⟩
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single π₂]
      · rw [Finset.sum_eq_single π₁]
        · have hSym : H π₂ π₁ = star (H π₁ π₂) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq π₂) π₁).symm
          simp [hSym, hHπ0]
        · intro k _ hk; simp [Ne.symm hk]
        · intro hm; exact (hm (Finset.mem_univ π₁)).elim
      · intro i _ hi; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hi]
      · intro hm; exact (hm (Finset.mem_univ π₂)).elim
    -- Apply `ctx.hAnn.1` to `localLiftA g₀ * M`:
    have hAnn1 : partialTraceRight ((localLiftA g₀ * M) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g₀ * M)ᴴ) = 0 :=
      (ctx.hAnn (localLiftA g₀ * M) (ctx.hG_mul _ hg₀ _ hM) X hX_ker).1
    -- Step 1: Show `M * (ω ⊗ X) * Mᴴ = Ω' ⊗ E_{r₁, r₂}` where `Ω' = (A₁ ⊗ C₁) ω (A₂ᴴ ⊗ C₂ᴴ)`:
    let Ω' : Matter := (A₁ ⊗ₖ C₁) * ctx.ω.matrix * (A₂ᴴ ⊗ₖ C₂ᴴ)
    have hM_conj : M * (ctx.ω.matrix ⊗ₖ X) * Mᴴ = Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ) := by
      -- First check `M (x, r) (y, π₁) = 0` for `r ≠ r₁` (and similarly for `π₂` and `r ≠ r₂`)!
      have hCol1 : ∀ (a₁' b₁' a₂' b₂' : Qubit) (r : BusLabel B), r ≠ r₁ →
          M ((a₁', b₁'), r) ((a₂', b₂'), π₁) = 0 := by
        intro a₁' b₁' a₂' b₂' r hr
        obtain ⟨π_r, A_r, C_r, hArU, hCrU, hMr⟩ := hProd r
        by_cases hπr : π₁ = π_r
        · exfalso
          have hOrth : ∀ (x₁ y₁ x₂ y₂ : Qubit),
              (A_r * A₁ᴴ) x₁ x₂ * (C_r * C₁ᴴ) y₁ y₂ = 0 := fun x₁ y₁ x₂ y₂ => by
            have hU0 := congrFun (congrFun hMU.2 ((x₁, y₁), r)) ((x₂, y₂), r₁)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
              hr, and_false, ↓reduceIte,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hU0
            have hSum : ∑ x : Qubit, ∑ y : Qubit, ∑ i : BusLabel B,
                M ((x₁, y₁), r) ((x, y), i) * star (M ((x₂, y₂), r₁) ((x, y), i)) =
                (A_r * A₁ᴴ) x₁ x₂ * (C_r * C₁ᴴ) y₁ y₂ := by
              simp_rw [hMr, hM1, ← hπr]
              trans ∑ x : Qubit, ∑ y : Qubit, (A_r x₁ x * C_r y₁ y) * star (A₁ x₂ x * C₁ y₂ y)
              · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single π₁]
                · simp
                · intro i _ hi; simp [hi]
                · intro hm; exact (hm (Finset.mem_univ π₁)).elim
              · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            rw [hSum] at hU0; exact hU0
          have hA_ne : ∃ p q : Qubit, (A_r * A₁ᴴ) p q ≠ 0 := by
            by_contra h; push_neg at h
            have hZ : A_r * A₁ᴴ = 0 := by ext p q; exact h p q
            have h1 : (A_r * A₁ᴴ) * (A₁ * A_rᴴ) = 1 := by
              calc _ = A_r * (A₁ᴴ * A₁) * A_rᴴ := by simp [Matrix.mul_assoc]
                _ = 1 := by rw [hA₁U.1, Matrix.mul_one, hArU.2]
            rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
          have hC_ne : ∃ p q : Qubit, (C_r * C₁ᴴ) p q ≠ 0 := by
            by_contra h; push_neg at h
            have hZ : C_r * C₁ᴴ = 0 := by ext p q; exact h p q
            have h1 : (C_r * C₁ᴴ) * (C₁ * C_rᴴ) = 1 := by
              calc _ = C_r * (C₁ᴴ * C₁) * C_rᴴ := by simp [Matrix.mul_assoc]
                _ = 1 := by rw [hC₁U.1, Matrix.mul_one, hCrU.2]
            rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
          obtain ⟨p₁, q₁, hApq⟩ := hA_ne; obtain ⟨p₂, q₂, hCpq⟩ := hC_ne
          exact mul_ne_zero hApq hCpq (hOrth p₁ p₂ q₁ q₂)
        · rw [hMr]; simp [hπr]
      have hCol2 : ∀ (a₁' b₁' a₂' b₂' : Qubit) (r : BusLabel B), r ≠ r₂ →
          M ((a₁', b₁'), r) ((a₂', b₂'), π₂) = 0 := by
        intro a₁' b₁' a₂' b₂' r hr
        obtain ⟨π_r, A_r, C_r, hArU, hCrU, hMr⟩ := hProd r
        by_cases hπr : π₂ = π_r
        · exfalso
          have hOrth : ∀ (x₁ y₁ x₂ y₂ : Qubit),
              (A_r * A₂ᴴ) x₁ x₂ * (C_r * C₂ᴴ) y₁ y₂ = 0 := fun x₁ y₁ x₂ y₂ => by
            have hU0 := congrFun (congrFun hMU.2 ((x₁, y₁), r)) ((x₂, y₂), r₂)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
              hr, and_false, ↓reduceIte,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at hU0
            have hSum : ∑ x : Qubit, ∑ y : Qubit, ∑ i : BusLabel B,
                M ((x₁, y₁), r) ((x, y), i) * star (M ((x₂, y₂), r₂) ((x, y), i)) =
                (A_r * A₂ᴴ) x₁ x₂ * (C_r * C₂ᴴ) y₁ y₂ := by
              simp_rw [hMr, hM2, ← hπr]
              trans ∑ x : Qubit, ∑ y : Qubit, (A_r x₁ x * C_r y₁ y) * star (A₂ x₂ x * C₂ y₂ y)
              · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                rw [Finset.sum_eq_single π₂]
                · simp
                · intro i _ hi; simp [hi]
                · intro hm; exact (hm (Finset.mem_univ π₂)).elim
              · simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum, star_mul]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
            rw [hSum] at hU0; exact hU0
          have hA_ne : ∃ p q : Qubit, (A_r * A₂ᴴ) p q ≠ 0 := by
            by_contra h; push_neg at h
            have hZ : A_r * A₂ᴴ = 0 := by ext p q; exact h p q
            have h1 : (A_r * A₂ᴴ) * (A₂ * A_rᴴ) = 1 := by
              calc _ = A_r * (A₂ᴴ * A₂) * A_rᴴ := by simp [Matrix.mul_assoc]
                _ = 1 := by rw [hA₂U.1, Matrix.mul_one, hArU.2]
            rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
          have hC_ne : ∃ p q : Qubit, (C_r * C₂ᴴ) p q ≠ 0 := by
            by_contra h; push_neg at h
            have hZ : C_r * C₂ᴴ = 0 := by ext p q; exact h p q
            have h1 : (C_r * C₂ᴴ) * (C₂ * C_rᴴ) = 1 := by
              calc _ = C_r * (C₂ᴴ * C₂) * C_rᴴ := by simp [Matrix.mul_assoc]
                _ = 1 := by rw [hC₂U.1, Matrix.mul_one, hCrU.2]
            rw [hZ, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
          obtain ⟨p₁, q₁, hApq⟩ := hA_ne; obtain ⟨p₂, q₂, hCpq⟩ := hC_ne
          exact mul_ne_zero hApq hCpq (hOrth p₁ p₂ q₁ q₂)
        · rw [hMr]; simp [hπr]
      ext ⟨⟨p₁, q₁⟩, s₁⟩ ⟨⟨p₂, q₂⟩, s₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        X, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      have hIn : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
            M ((p₁, q₁), s₁) ((x₁, x₂), k) * (ctx.ω.matrix (x₁, x₂) (y₁, y₂) * (if π₁ = k ∧ π₂ = l then 1 else 0))) =
          if l = π₂ then ∑ x₁ : Qubit, ∑ x₂ : Qubit,
            M ((p₁, q₁), s₁) ((x₁, x₂), π₁) * ctx.ω.matrix (x₁, x₂) (y₁, y₂) else 0 := by
        intro y₁ y₂ l
        by_cases hl : l = π₂
        · subst hl
          simp only [↓reduceIte]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single π₁]
          · simp
          · intro k _ hk; simp [Ne.symm hk]
          · intro hm; exact (hm (Finset.mem_univ π₁)).elim
        · simp only [hl, ↓reduceIte]
          refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
            Finset.sum_eq_zero fun k _ => by simp [Ne.symm hl]
      simp_rw [hIn]
      trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, M ((p₁, q₁), s₁) ((x₁, x₂), π₁) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) *
          star (M ((p₂, q₂), s₂) ((y₁, y₂), π₂))
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        rw [Finset.sum_eq_single π₂]
        · simp
        · intro l _ hl; simp [hl]
        · intro hm; exact (hm (Finset.mem_univ π₂)).elim
      · by_cases hs1 : s₁ = r₁ <;> by_cases hs2 : s₂ = r₂
        · subst hs1; subst hs2
          simp only [hM1, hM2, Ω', Matrix.mul_apply, Matrix.kroneckerMap_apply,
            Matrix.conjTranspose_apply, star_mul, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit),
            ↓reduceIte, and_self, mul_one]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
        · simp only [hs1, Ne.symm hs2, and_false, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [hCol2 _ _ _ _ s₂ hs2]
        · simp only [Ne.symm hs1, false_and, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => ?_
          have h0 : ∑ x₁ : Qubit, ∑ x₂ : Qubit, M ((p₁, q₁), s₁) ((x₁, x₂), π₁) * ctx.ω.matrix (x₁, x₂) (y₁, y₂) = 0 :=
            Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => by simp [hCol1 _ _ _ _ s₁ hs1]
          rw [h0, zero_mul]
        · simp only [Ne.symm hs1, false_and, ↓reduceIte, mul_zero]
          refine Finset.sum_eq_zero fun y₁ _ => Finset.sum_eq_zero fun y₂ _ => by simp [hCol2 _ _ _ _ s₂ hs2]
    -- Step 2: Plug `hM_conj` into `hAnn1` and extract `(U₁ᴴ * rawSliceA Ω' b₁' b₂' * U₁) 0 1 = 0` for all `b₁', b₂'`!
    have hAnn2 : partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) = 0 := by
      have hAssoc : (localLiftA g₀ * M) * (ctx.ω.matrix ⊗ₖ X) * (localLiftA g₀ * M)ᴴ =
          localLiftA g₀ * (M * (ctx.ω.matrix ⊗ₖ X) * Mᴴ) * (localLiftA g₀)ᴴ := by
        simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      rw [hAssoc, hM_conj] at hAnn1; exact hAnn1
    have hr1Act : IsActive H r₁ := ⟨r₂, hHr12⟩
    have hr2Act : IsActive H r₂ := ⟨r₁, by
      have hS : H r₂ r₁ = star (H r₁ r₂) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq r₂) r₁).symm
      rw [hS]; exact star_ne_zero.mpr hHr12⟩
    -- Evaluate `((D.U₀ᴴ ⊗ 1) * partialTraceRight(...) * (D.U₀ ⊗ 1)) (0, b₁') (1, b₂') = 0`!
    have hSlice0 : ∀ b₁' b₂' : Qubit, (D.U₁ᴴ * rawSliceA Ω' b₁' b₂' * D.U₁) 0 1 = 0 := by
      intro b₁' b₂'
      have hMat0 : ((D.U₀ᴴ ⊗ₖ (1 : QMat)) *
          partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) *
          (D.U₀ ⊗ₖ (1 : QMat))) (0, b₁') (1, b₂') = 0 := by
        rw [hAnn2, Matrix.mul_zero, Matrix.zero_mul]; rfl
      -- Compute the `(p, b₁'), (q, b₂')` entry of `partialTraceRight (...)`:
      have hPTR : ∀ p q : Qubit,
          partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) (p, b₁') (q, b₂') =
          ∑ r : BusLabel B, ∑ x : Qubit, ∑ y : Qubit,
            g₀ (p, r) (x, r₁) * Ω' (x, b₁') (y, b₂') * star (g₀ (q, r) (y, r₂)) := by
        intro p q
        simp only [partialTraceRight, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.single, Matrix.of_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
            (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
              localLiftA g₀ ((p, b₁'), r) ((x₁, x₂), k) * (Ω' (x₁, x₂) (y₁, y₂) * (if r₁ = k ∧ r₂ = l then 1 else 0))) =
            if l = r₂ then ∑ x : Qubit, g₀ (p, r) (x, r₁) * Ω' (x, b₁') (y₁, y₂) else 0 := by
          intro y₁ y₂ l
          by_cases hl : l = r₂
          · subst hl; simp only [↓reduceIte]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single b₁']
            · rw [Finset.sum_eq_single r₁]
              · simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
              · intro k _ hk; simp [Ne.symm hk]
              · intro hm; exact (hm (Finset.mem_univ r₁)).elim
            · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by
                simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hx2]
            · intro hm; exact (hm (Finset.mem_univ b₁')).elim
          · simp only [hl, ↓reduceIte]
            refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
              Finset.sum_eq_zero fun k _ => by simp [Ne.symm hl]
        simp_rw [hS1]
        trans ∑ y : Qubit, (∑ x : Qubit, g₀ (p, r) (x, r₁) * Ω' (x, b₁') (y, b₂')) * star (g₀ (q, r) (y, r₂))
        · refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_eq_single b₂']
          · rw [Finset.sum_eq_single r₂]
            · simp [HeadlineShadowGQFTExclusion.localLiftA_apply]
            · intro l _ hl; simp [hl]
            · intro hm; exact (hm (Finset.mem_univ r₂)).elim
          · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by
              simp [HeadlineShadowGQFTExclusion.localLiftA_apply, Ne.symm hy2]
          · intro hm; exact (hm (Finset.mem_univ b₂')).elim
        · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
      -- Now multiply by `D.U₀ᴴ` on left (row 0) and `D.U₀` on right (col 1):
      have hLHS_eq : ((D.U₀ᴴ ⊗ₖ (1 : QMat)) *
          partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) *
          (D.U₀ ⊗ₖ (1 : QMat))) (0, b₁') (1, b₂') =
          ((D.c_norm : ℝ) : ℂ) * star (H r₁ r₂) * (D.U₁ᴴ * rawSliceA Ω' b₁' b₂' * D.U₁) 0 1 := by
        have hLeft : ∀ (r : BusLabel B) (x : Qubit),
            ∑ p : Qubit, star (D.U₀ p 0) * g₀ (p, r) (x, r₁) =
            D.W_g r r₁ * star (D.U₁ x 0) := fun r x => by
          have hT : ∀ p : Qubit, star (D.U₀ p 0) * g₀ (p, r) (x, r₁) =
              D.W_g r r₁ * star (D.U₁ x 0) * (star (D.U₀ p 0) * D.U₀ p 0) +
              (∑ k : BusLabel B, (if IsActive H k then D.W_g r k else 0) * D.W_act k r₁) * star (D.U₁ x 1) *
                (star (D.U₀ p 0) * D.U₀ p 1) := fun p => by
            rw [D.hg_act p x r r₁ hr1Act]; simp only [hr1Act, ↓reduceIte]; ring
          simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h00 : ∑ p : Qubit, star (D.U₀ p 0) * D.U₀ p 0 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun D.hU₀L 0) 0
          have h01 : ∑ p : Qubit, star (D.U₀ p 0) * D.U₀ p 1 = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun D.hU₀L 0) 1
          rw [h00, h01, mul_one, mul_zero, add_zero]
        have hRight : ∀ (r : BusLabel B) (y : Qubit),
            ∑ q : Qubit, star (g₀ (q, r) (y, r₂)) * D.U₀ q 1 =
            star (∑ k : BusLabel B, (if IsActive H k then D.W_g r k else 0) * D.W_act k r₂) * D.U₁ y 1 := fun r y => by
          have hT : ∀ q : Qubit, star (g₀ (q, r) (y, r₂)) * D.U₀ q 1 =
              star (D.W_g r r₂) * D.U₁ y 0 * (star (D.U₀ q 0) * D.U₀ q 1) +
              star (∑ k : BusLabel B, (if IsActive H k then D.W_g r k else 0) * D.W_act k r₂) * D.U₁ y 1 *
                (star (D.U₀ q 1) * D.U₀ q 1) := fun q => by
            rw [D.hg_act q y r r₂ hr2Act]; simp only [hr2Act, ↓reduceIte, star_add, star_mul, star_star]; ring
          simp_rw [hT, Finset.sum_add_distrib, ← Finset.mul_sum]
          have h01 : ∑ q : Qubit, star (D.U₀ q 0) * D.U₀ q 1 = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun D.hU₀L 0) 1
          have h11 : ∑ q : Qubit, star (D.U₀ q 1) * D.U₀ q 1 = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun D.hU₀L 1) 1
          rw [h01, h11, mul_zero, mul_one, zero_add]
        have hWsum : ∑ r : BusLabel B, D.W_g r r₁ *
            star (∑ k : BusLabel B, (if IsActive H k then D.W_g r k else 0) * D.W_act k r₂) =
            ((D.c_norm : ℝ) : ℂ) * star (H r₁ r₂) := by
          simp only [star_sum, star_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single r₁]
          · simp only [hr1Act, ↓reduceIte]
            have h1 : ∑ r : BusLabel B, D.W_g r r₁ * (star (D.W_act r₁ r₂) * star (D.W_g r r₁)) =
                (∑ r : BusLabel B, star (D.W_g r r₁) * D.W_g r r₁) * star (D.W_act r₁ r₂) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
            have hWg1 : ∑ r : BusLabel B, star (D.W_g r r₁) * D.W_g r r₁ = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun D.hWgL r₁) r₁
            rw [h1, hWg1, one_mul, D.hWact_def r₁ r₂]
            simp only [hr1Act, hr2Act, and_self, ↓reduceIte, hr12, star_mul, Complex.star_def, Complex.conj_ofReal]
            ring
          · intro k _ hk
            by_cases hkA : IsActive H k
            · simp only [hkA, ↓reduceIte]
              have h1 : ∑ r : BusLabel B, D.W_g r r₁ * (star (D.W_act k r₂) * star (D.W_g r k)) =
                  (∑ r : BusLabel B, star (D.W_g r k) * D.W_g r r₁) * star (D.W_act k r₂) := by
                rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun r _ => by ring
              have hWg0 : ∑ r : BusLabel B, star (D.W_g r k) * D.W_g r r₁ = 0 := by
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hk] using congrFun (congrFun D.hWgL k) r₁
              rw [h1, hWg0, zero_mul]
            · simp [hkA]
          · intro hm; exact (hm (Finset.mem_univ r₁)).elim
        -- Assemble the triple sum:
        have hExp : ((D.U₀ᴴ ⊗ₖ (1 : QMat)) *
            partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) *
            (D.U₀ ⊗ₖ (1 : QMat))) (0, b₁') (1, b₂') =
            ∑ p : Qubit, ∑ q : Qubit, star (D.U₀ p 0) *
              partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) (p, b₁') (q, b₂') *
              D.U₀ q 1 := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          trans ∑ q : Qubit, (∑ p : Qubit, star (D.U₀ p 0) *
              partialTraceRight (localLiftA g₀ * (Ω' ⊗ₖ Matrix.single r₁ r₂ (1 : ℂ)) * (localLiftA g₀)ᴴ) (p, b₁') (q, b₂')) *
              D.U₀ q 1
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [Finset.sum_eq_single b₂']
            · simp only [↓reduceIte, mul_one]; congr 1
              refine Finset.sum_congr rfl fun p _ => ?_
              rw [Finset.sum_eq_single b₁']
              · simp
              · intro x _ hx; simp [Ne.symm hx]
              · intro hm; exact (hm (Finset.mem_univ b₁')).elim
            · intro y _ hy; simp [hy]
            · intro hm; exact (hm (Finset.mem_univ b₂')).elim
          · simp_rw [Finset.sum_mul]; rw [Finset.sum_comm]
        rw [hExp]
        simp_rw [hPTR]
        calc ∑ p : Qubit, ∑ q : Qubit, star (D.U₀ p 0) *
                (∑ r : BusLabel B, ∑ x : Qubit, ∑ y : Qubit,
                  g₀ (p, r) (x, r₁) * Ω' (x, b₁') (y, b₂') * star (g₀ (q, r) (y, r₂))) * D.U₀ q 1
            = ∑ r : BusLabel B, ∑ x : Qubit, ∑ y : Qubit,
                (∑ p : Qubit, star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                (∑ q : Qubit, star (g₀ (q, r) (y, r₂)) * D.U₀ q 1) := by
                  have hMove : ∀ p q : Qubit,
                      star (D.U₀ p 0) * (∑ r : BusLabel B, ∑ x : Qubit, ∑ y : Qubit,
                        g₀ (p, r) (x, r₁) * Ω' (x, b₁') (y, b₂') * star (g₀ (q, r) (y, r₂))) * D.U₀ q 1 =
                      ∑ r : BusLabel B, ∑ x : Qubit, ∑ y : Qubit,
                        (star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                        (star (g₀ (q, r) (y, r₂)) * D.U₀ q 1) := fun p q => by
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun x _ => ?_
                    rw [Finset.mul_sum, Finset.sum_mul]
                    refine Finset.sum_congr rfl fun y _ => by ring
                  simp_rw [hMove]
                  -- Swap `(p, q)` past `(r, x, y)`:
                  trans ∑ r : BusLabel B, ∑ p : Qubit, ∑ q : Qubit, ∑ x : Qubit, ∑ y : Qubit,
                      (star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                      (star (g₀ (q, r) (y, r₂)) * D.U₀ q 1)
                  · trans ∑ p : Qubit, ∑ r : BusLabel B, ∑ q : Qubit, ∑ x : Qubit, ∑ y : Qubit,
                        (star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                        (star (g₀ (q, r) (y, r₂)) * D.U₀ q 1)
                    · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
                    · rw [Finset.sum_comm]
                  · refine Finset.sum_congr rfl fun r _ => ?_
                    trans ∑ x : Qubit, ∑ y : Qubit, ∑ p : Qubit, ∑ q : Qubit,
                        (star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                        (star (g₀ (q, r) (y, r₂)) * D.U₀ q 1)
                    · trans ∑ p : Qubit, ∑ x : Qubit, ∑ y : Qubit, ∑ q : Qubit,
                          (star (D.U₀ p 0) * g₀ (p, r) (x, r₁)) * Ω' (x, b₁') (y, b₂') *
                          (star (g₀ (q, r) (y, r₂)) * D.U₀ q 1)
                      · refine Finset.sum_congr rfl fun p _ => ?_
                        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
                    · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
                      simp_rw [Finset.sum_mul, Finset.mul_sum]
          _ = (∑ r : BusLabel B, D.W_g r r₁ *
                star (∑ k : BusLabel B, (if IsActive H k then D.W_g r k else 0) * D.W_act k r₂)) *
              (∑ x : Qubit, ∑ y : Qubit, star (D.U₁ x 0) * Ω' (x, b₁') (y, b₂') * D.U₁ y 1) := by
                simp_rw [hLeft, hRight, Finset.sum_mul]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => by ring
          _ = ((D.c_norm : ℝ) : ℂ) * star (H r₁ r₂) * (D.U₁ᴴ * rawSliceA Ω' b₁' b₂' * D.U₁) 0 1 := by
                rw [hWsum]; congr 1
                simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, rawSliceA, Finset.sum_mul]
                rw [Finset.sum_comm]
      rw [hLHS_eq] at hMat0
      have hc_ne : ((D.c_norm : ℝ) : ℂ) ≠ 0 := by exact_mod_cast D.hc_pos.ne'
      exact (mul_eq_zero.mp hMat0).resolve_left (mul_ne_zero hc_ne (star_ne_zero.mpr hHr12))
    -- Step 3: Contradict `HasFullAliceSliceSpan ctx.ω.matrix`!
    let E01 : QMat := Matrix.of fun p q => if p = 0 ∧ q = 1 then 1 else 0
    obtain ⟨c, hc⟩ := hFull (A₁ᴴ * D.U₁ * E01 * D.U₁ᴴ * A₂)
    have hRawΩ : ∀ b₁' b₂' : Qubit, rawSliceA Ω' b₁' b₂' =
        ∑ d₁ : Qubit, ∑ d₂ : Qubit,
          (C₁ b₁' d₁ * star (C₂ b₂' d₂)) • (A₁ * rawSliceA ctx.ω.matrix d₁ d₂ * A₂ᴴ) := by
      intro b₁' b₂'; ext x y
      simp only [rawSliceA, Ω', Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      trans ∑ p₂ : Qubit, ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
          (A₁ x p₁ * C₁ b₁' q₁) * ctx.ω.matrix (p₁, q₁) (p₂, q₂) * (star (A₂ y p₂) * star (C₂ b₂' q₂))
      · refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
        simp_rw [Finset.sum_mul]
      · trans ∑ q₁ : Qubit, ∑ q₂ : Qubit, ∑ p₂ : Qubit, ∑ p₁ : Qubit,
            (A₁ x p₁ * C₁ b₁' q₁) * ctx.ω.matrix (p₁, q₁) (p₂, q₂) * (star (A₂ y p₂) * star (C₂ b₂' q₂))
        · rw [Finset.sum_comm]
          trans ∑ q₂ : Qubit, ∑ q₁ : Qubit, ∑ p₂ : Qubit, ∑ p₁ : Qubit,
              (A₁ x p₁ * C₁ b₁' q₁) * ctx.ω.matrix (p₁, q₁) (p₂, q₂) * (star (A₂ y p₂) * star (C₂ b₂' q₂))
          · refine Finset.sum_congr rfl fun q₂ _ => ?_
            trans ∑ p₂ : Qubit, ∑ q₁ : Qubit, ∑ p₁ : Qubit,
                (A₁ x p₁ * C₁ b₁' q₁) * ctx.ω.matrix (p₁, q₁) (p₂, q₂) * (star (A₂ y p₂) * star (C₂ b₂' q₂))
            · refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_comm
            · rw [Finset.sum_comm]
          · rw [Finset.sum_comm]
        · refine Finset.sum_congr rfl fun q₁ _ => Finset.sum_congr rfl fun q₂ _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₂ _ => ?_
          rw [Finset.sum_mul, Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => by ring
    have hRecover : ∑ b₁' : Qubit, ∑ b₂' : Qubit,
        (∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) • rawSliceA Ω' b₁' b₂' =
        D.U₁ * E01 * D.U₁ᴴ := by
      simp_rw [hRawΩ, Finset.smul_sum, smul_smul]
      trans ∑ d₁ : Qubit, ∑ d₂ : Qubit,
          (∑ b₁' : Qubit, ∑ b₂' : Qubit,
            (∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) * (C₁ b₁' d₁ * star (C₂ b₂' d₂))) •
          (A₁ * rawSliceA ctx.ω.matrix d₁ d₂ * A₂ᴴ)
      · trans ∑ d₁ : Qubit, ∑ d₂ : Qubit, ∑ b₁' : Qubit, ∑ b₂' : Qubit,
            ((∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) * (C₁ b₁' d₁ * star (C₂ b₂' d₂))) •
            (A₁ * rawSliceA ctx.ω.matrix d₁ d₂ * A₂ᴴ)
        · trans ∑ b₁' : Qubit, ∑ d₁ : Qubit, ∑ d₂ : Qubit, ∑ b₂' : Qubit,
              ((∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) * (C₁ b₁' d₁ * star (C₂ b₂' d₂))) •
              (A₁ * rawSliceA ctx.ω.matrix d₁ d₂ * A₂ᴴ)
          · refine Finset.sum_congr rfl fun b₁' _ => ?_
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
          · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
          simp_rw [← Finset.sum_smul]
      · have hCoeff : ∀ d₁ d₂ : Qubit,
            (∑ b₁' : Qubit, ∑ b₂' : Qubit,
              (∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) * (C₁ b₁' d₁ * star (C₂ b₂' d₂))) =
            c (d₁, d₂) := fun d₁ d₂ => by
          have hT : ∀ b₁' b₂' : Qubit,
              (∑ p : Qubit × Qubit, c p * star (C₁ b₁' p.1) * C₂ b₂' p.2) * (C₁ b₁' d₁ * star (C₂ b₂' d₂)) =
              ∑ p₁ : Qubit, ∑ p₂ : Qubit, c (p₁, p₂) * (star (C₁ b₁' p₁) * C₁ b₁' d₁) * (star (C₂ b₂' d₂) * C₂ b₂' p₂) := by
            intro b₁' b₂'
            rw [Fintype.sum_prod_type, Finset.sum_mul]
            refine Finset.sum_congr rfl fun p₁ _ => ?_
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun p₂ _ => by ring
          simp_rw [hT]
          trans ∑ p₁ : Qubit, ∑ p₂ : Qubit, c (p₁, p₂) *
              (∑ b₁' : Qubit, star (C₁ b₁' p₁) * C₁ b₁' d₁) *
              (∑ b₂' : Qubit, star (C₂ b₂' d₂) * C₂ b₂' p₂)
          · trans ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ b₁' : Qubit, ∑ b₂' : Qubit,
                c (p₁, p₂) * (star (C₁ b₁' p₁) * C₁ b₁' d₁) * (star (C₂ b₂' d₂) * C₂ b₂' p₂)
            · trans ∑ b₁' : Qubit, ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ b₂' : Qubit,
                  c (p₁, p₂) * (star (C₁ b₁' p₁) * C₁ b₁' d₁) * (star (C₂ b₂' d₂) * C₂ b₂' p₂)
              · refine Finset.sum_congr rfl fun b₁' _ => ?_
                rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
              · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
            · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_congr rfl fun p₂ _ => ?_
              rw [Finset.sum_comm, Finset.mul_sum]
              refine Finset.sum_congr rfl fun b₂' _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
          · rw [Finset.sum_eq_single d₁]
            · rw [Finset.sum_eq_single d₂]
              · have hC1 : ∑ b₁' : Qubit, star (C₁ b₁' d₁) * C₁ b₁' d₁ = 1 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hC₁U.1 d₁) d₁
                have hC2 : ∑ b₂' : Qubit, star (C₂ b₂' d₂) * C₂ b₂' d₂ = 1 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hC₂U.1 d₂) d₂
                rw [hC1, hC2, mul_one, mul_one]
              · intro p₂ _ hp2
                have hC2 : ∑ b₂' : Qubit, star (C₂ b₂' d₂) * C₂ b₂' p₂ = 0 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hp2] using congrFun (congrFun hC₂U.1 d₂) p₂
                rw [hC2, mul_zero]
              · intro hm; exact (hm (Finset.mem_univ d₂)).elim
            · intro p₁ _ hp1
              refine Finset.sum_eq_zero fun p₂ _ => ?_
              have hC1 : ∑ b₁' : Qubit, star (C₁ b₁' p₁) * C₁ b₁' d₁ = 0 := by
                simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hp1] using congrFun (congrFun hC₁U.1 p₁) d₁
              rw [hC1, mul_zero, zero_mul]
            · intro hm; exact (hm (Finset.mem_univ d₁)).elim
        simp_rw [hCoeff]
        have hSumEq : ∑ d₁ : Qubit, ∑ d₂ : Qubit, c (d₁, d₂) • (A₁ * rawSliceA ctx.ω.matrix d₁ d₂ * A₂ᴴ) =
            A₁ * (∑ p : Qubit × Qubit, c p • siteASlice ctx.ω.matrix p.1 p.2) * A₂ᴴ := by
          rw [Fintype.sum_prod_type, Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun d₁ _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun d₂ _ => by
            have hSl : rawSliceA ctx.ω.matrix d₁ d₂ = siteASlice ctx.ω.matrix d₁ d₂ := rfl
            rw [hSl]; simp
        rw [hSumEq, ← hc]
        calc A₁ * (A₁ᴴ * D.U₁ * E01 * D.U₁ᴴ * A₂) * A₂ᴴ
            = (A₁ * A₁ᴴ) * D.U₁ * E01 * D.U₁ᴴ * (A₂ * A₂ᴴ) := by simp [Matrix.mul_assoc]
          _ = D.U₁ * E01 * D.U₁ᴴ := by rw [hA₁U.2, hA₂U.2, Matrix.one_mul, Matrix.mul_one]
    have hOne : (D.U₁ᴴ * (D.U₁ * E01 * D.U₁ᴴ) * D.U₁) 0 1 = 1 := by
      have hM : D.U₁ᴴ * (D.U₁ * E01 * D.U₁ᴴ) * D.U₁ = E01 := by
        calc _ = (D.U₁ᴴ * D.U₁) * E01 * (D.U₁ᴴ * D.U₁) := by simp [Matrix.mul_assoc]
          _ = E01 := by rw [D.hU₁L, Matrix.one_mul, Matrix.mul_one]
      rw [hM]; simp [E01]
    have hZero : (D.U₁ᴴ * (D.U₁ * E01 * D.U₁ᴴ) * D.U₁) 0 1 = 0 := by
      rw [← hRecover, Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun b₁' _ => ?_
      rw [Matrix.mul_sum, Matrix.sum_mul]
      simp only [Matrix.sum_apply]
      refine Finset.sum_eq_zero fun b₂' _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul, hSlice0 b₁' b₂', mul_zero]
    exact one_ne_zero (hOne.symm.trans hZero)

/-- If `PreservesDiag ctx.T`, then every `compressedEffect ctx.ω.matrix ctx.T r` is purely diagonal,
so all `compressedEffect` matrices pairwise commute. -/
lemma compressedEffect_commute_of_preservesDiag (ctx : QuantumContext B)
    (hDiag : PreservesDiag ctx.T) :
    ∀ r₁ r₂ : BusLabel B,
      Commute (compressedEffect ctx.ω.matrix ctx.T r₁) (compressedEffect ctx.ω.matrix ctx.T r₂) := by
  have hOff0 : ∀ r j i : BusLabel B, j ≠ i → compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
    intro r j i hji
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp only [and_true]
        have hS : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l then 1 else 0))) =
            star (ctx.T (y, r) (q, j)) := by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ y)).elim
        rw [hS]
        by_cases ht1 : ctx.T (y, r) (q, j) = 0
        · simp [ht1]
        · by_cases ht2 : ctx.T (y, r) (p, i) = 0
          · simp [ht2]
          · exact (hji (hDiag y q r j i ht1 y p ht2)).elim
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  intro r₁ r₂
  rw [Commute, SemiconjBy]; ext j i
  simp only [Matrix.mul_apply]
  by_cases hji : j = i
  · subst hji
    rw [Finset.sum_eq_single j, Finset.sum_eq_single j]
    · ring
    · intro k _ hk; simp [hOff0 r₂ j k hk.symm]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
    · intro k _ hk; simp [hOff0 r₁ j k hk.symm]
    · intro hm; exact (hm (Finset.mem_univ j)).elim
  · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _
      by_cases hkj : k = j
      · rw [hkj]; simp [hOff0 r₁ j i hji]
      · simp [hOff0 r₂ j k (Ne.symm hkj)]
    · intro k _
      by_cases hkj : k = j
      · rw [hkj]; simp [hOff0 r₂ j i hji]
      · simp [hOff0 r₁ j k (Ne.symm hkj)]

/-- If `PreservesHBlocks H ctx.T` and every active vertex of `H` has degree `1`,
then all `compressedEffect ctx.ω.matrix ctx.T r` pairwise commute! -/
lemma compressedEffect_commute_of_preservesHBlocks_deg1 (ctx : QuantumContext B)
    (H : BusMat B) (hH : H.IsHermitian)
    (hActiveDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z)
    (hBlocks : PreservesHBlocks H ctx.T) :
    ∀ r₁ r₂ : BusLabel B,
      Commute (compressedEffect ctx.ω.matrix ctx.T r₁) (compressedEffect ctx.ω.matrix ctx.T r₂) := by
  have hTU := ctx.hG_unit ctx.T ctx.hT_mem
  have hAdj_symm : ∀ x y : BusLabel B, H x y ≠ 0 → H y x ≠ 0 := fun x y hxy => by
    have hS : H y x = star (H x y) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq y) x).symm
    rw [hS]; exact star_ne_zero.mpr hxy
  have hSame_symm : ∀ x y, SameHBlock H x y → SameHBlock H y x := by
    intro x y h; rcases h with rfl | hHxy
    · exact Or.inl rfl
    · exact Or.inr (hAdj_symm x y hHxy)
  have hSame_trans : ∀ x y z, SameHBlock H x y → SameHBlock H y z → SameHBlock H x z := by
    intro x y z h1 h2
    rcases h1 with rfl | h1; · exact h2
    rcases h2 with rfl | h2; · exact Or.inr h1
    exact Or.inl (hActiveDeg1 y x z (hAdj_symm x y h1) h2)
  -- For every row `r`, pick a witness column `colRep r` such that `ctx.T (_, r) (_, colRep r) ≠ 0`:
  have hExCol : ∀ r : BusLabel B, ∃ i : BusLabel B, ∃ x y : Path, ctx.T (x, r) (y, i) ≠ 0 := fun r => by
    by_contra h; push_neg at h
    have h1 := congrFun (congrFun hTU.2 ((0, 0), r)) ((0, 0), r)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
    have h0 : ∑ y : Path, ∑ i : BusLabel B, ctx.T ((0, 0), r) (y, i) * star (ctx.T ((0, 0), r) (y, i)) = 0 :=
      Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun i _ => by simp [h i (0, 0) y]
    rw [h0] at h1; exact zero_ne_one h1
  let colRep : BusLabel B → BusLabel B := fun r => Classical.choose (hExCol r)
  have hRowSupp : ∀ (r i : BusLabel B) (x y : Path), ctx.T (x, r) (y, i) ≠ 0 → SameHBlock H i (colRep r) := by
    intro r i x y hne
    obtain ⟨x₀, y₀, h0⟩ := Classical.choose_spec (hExCol r)
    exact hBlocks x y r r i (colRep r) (Or.inl rfl) hne x₀ y₀ h0
  -- Hence `M r j i = 0` unless `SameHBlock H j (colRep r) ∧ SameHBlock H i (colRep r)`:
  have hM_supp : ∀ (r j i : BusLabel B),
      ¬ (SameHBlock H j (colRep r) ∧ SameHBlock H i (colRep r)) →
      compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
    intro r j i hNot
    simp only [compressedEffect]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
    have h0 : (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) = 0 := by
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
      refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
      by_cases hkr : r = k
      · subst hkr
        simp only [and_true]
        have hS : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l then 1 else 0))) =
            star (ctx.T (y, r) (q, j)) := by
          rw [Finset.sum_eq_single y]
          · rw [Finset.sum_eq_single r]
            · simp
            · intro l _ hl; simp [Ne.symm hl]
            · intro hm; exact (hm (Finset.mem_univ r)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ y)).elim
        rw [hS]
        by_cases ht1 : ctx.T (y, r) (q, j) = 0
        · simp [ht1]
        · by_cases ht2 : ctx.T (y, r) (p, i) = 0
          · simp [ht2]
          · exact (hNot ⟨hRowSupp r j y q ht1, hRowSupp r i y p ht2⟩).elim
      · have hS0 : (∑ x : Path, ∑ l : BusLabel B,
            star (ctx.T (x, l) (q, j)) * ((if x = y then (1 : ℂ) else 0) * (if r = l ∧ r = k then 1 else 0))) = 0 :=
          Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun l _ => by simp [hkr]
        rw [hS0, zero_mul]
    rw [h0, mul_zero]
  -- Counting: for any class `E_c := { i | SameHBlock H i c }`, the rows `S_c := { r | SameHBlock H (colRep r) c }`
  -- satisfy `S_c.card = E_c.card`! And `E_c.card ≤ 2` by `hActiveDeg1`!
  have hCardEq : ∀ c : BusLabel B,
      (Finset.univ.filter fun r : BusLabel B => SameHBlock H (colRep r) c).card =
      (Finset.univ.filter fun i : BusLabel B => SameHBlock H i c).card := by
    intro c
    let S_c : Finset (BusLabel B) := Finset.univ.filter fun r => SameHBlock H (colRep r) c
    let E_c : Finset (BusLabel B) := Finset.univ.filter fun i => SameHBlock H i c
    have hNormS : (∑ r ∈ S_c, ∑ x : Path, ∑ y : Path, ∑ i ∈ E_c, Complex.normSq (ctx.T (x, r) (y, i))) =
        (4 : ℝ) * (S_c.card : ℝ) := by
      have hRow1 : ∀ r ∈ S_c, ∑ x : Path, ∑ y : Path, ∑ i ∈ E_c, Complex.normSq (ctx.T (x, r) (y, i)) = 4 := by
        intro r hr
        have hrc : SameHBlock H (colRep r) c := (Finset.mem_filter.mp hr).2
        have hx1 : ∀ x : Path, ∑ y : Path, ∑ i ∈ E_c, Complex.normSq (ctx.T (x, r) (y, i)) = 1 := fun x => by
          have h1 := congrFun (congrFun hTU.2 (x, r)) (x, r)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
          have hRe := congrArg Complex.re h1
          have hT : ∀ (y : Path) (i : BusLabel B),
              (ctx.T (x, r) (y, i) * star (ctx.T (x, r) (y, i))).re = Complex.normSq (ctx.T (x, r) (y, i)) :=
            fun y i => by rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
          have hTot : ∑ y : Path, ∑ i : BusLabel B, Complex.normSq (ctx.T (x, r) (y, i)) = 1 := by
            simpa [Complex.re_sum, hT] using hRe
          rw [← hTot]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.sum_subset (Finset.subset_univ E_c)]
          intro i _ hi
          by_contra h0
          have hne0 : ctx.T (x, r) (y, i) ≠ 0 := fun ht => h0 (by simp [ht])
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hSame_trans i (colRep r) c (hRowSupp r i x y hne0) hrc⟩)
        simp_rw [hx1, Finset.sum_const, Finset.card_univ]
        norm_num
      rw [Finset.sum_congr rfl hRow1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hNormE : (∑ r ∈ S_c, ∑ x : Path, ∑ y : Path, ∑ i ∈ E_c, Complex.normSq (ctx.T (x, r) (y, i))) =
        (4 : ℝ) * (E_c.card : ℝ) := by
      have hSwap : (∑ r ∈ S_c, ∑ x : Path, ∑ y : Path, ∑ i ∈ E_c, Complex.normSq (ctx.T (x, r) (y, i))) =
          ∑ i ∈ E_c, ∑ y : Path, ∑ x : Path, ∑ r ∈ S_c, Complex.normSq (ctx.T (x, r) (y, i)) := by
        trans ∑ r ∈ S_c, ∑ i ∈ E_c, ∑ x : Path, ∑ y : Path, Complex.normSq (ctx.T (x, r) (y, i))
        · refine Finset.sum_congr rfl fun r _ => ?_
          trans ∑ x : Path, ∑ i ∈ E_c, ∑ y : Path, Complex.normSq (ctx.T (x, r) (y, i))
          · refine Finset.sum_congr rfl fun x _ => Finset.sum_comm
          · rw [Finset.sum_comm]
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ => ?_
          trans ∑ y : Path, ∑ r ∈ S_c, ∑ x : Path, Complex.normSq (ctx.T (x, r) (y, i))
          · trans ∑ r ∈ S_c, ∑ y : Path, ∑ x : Path, Complex.normSq (ctx.T (x, r) (y, i))
            · refine Finset.sum_congr rfl fun r _ => Finset.sum_comm
            · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
      rw [hSwap]
      have hCol1 : ∀ i ∈ E_c, ∑ y : Path, ∑ x : Path, ∑ r ∈ S_c, Complex.normSq (ctx.T (x, r) (y, i)) = 4 := by
        intro i hi
        have hic : SameHBlock H i c := (Finset.mem_filter.mp hi).2
        have hy1 : ∀ y : Path, ∑ x : Path, ∑ r ∈ S_c, Complex.normSq (ctx.T (x, r) (y, i)) = 1 := fun y => by
          have h1 := congrFun (congrFun hTU.1 (y, i)) (y, i)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)] at h1
          have hRe := congrArg Complex.re h1
          have hT : ∀ (x : Path) (r : BusLabel B),
              (star (ctx.T (x, r) (y, i)) * ctx.T (x, r) (y, i)).re = Complex.normSq (ctx.T (x, r) (y, i)) :=
            fun x r => by rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
          have hTot : ∑ x : Path, ∑ r : BusLabel B, Complex.normSq (ctx.T (x, r) (y, i)) = 1 := by
            simpa [Complex.re_sum, hT] using hRe
          rw [← hTot]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_subset (Finset.subset_univ S_c)]
          intro r _ hr
          by_contra h0
          have hne0 : ctx.T (x, r) (y, i) ≠ 0 := fun ht => h0 (by simp [ht])
          exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
            hSame_trans (colRep r) i c (hSame_symm i (colRep r) (hRowSupp r i x y hne0)) hic⟩)
        simp_rw [hy1, Finset.sum_const, Finset.card_univ]
        norm_num
      rw [Finset.sum_congr rfl hCol1, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hReal : (S_c.card : ℝ) = (E_c.card : ℝ) := by linarith
    exact_mod_cast hReal
  -- Sum of all `compressedEffect` matrices is `1`:
  have hSumOne : ∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r = 1 := by
    ext j i
    simp only [Matrix.sum_apply, compressedEffect, Matrix.one_apply]
    have hSumM : ∀ p q : Path,
        ∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
        if q = p ∧ j = i then 1 else 0 := fun p q => by
      rw [← Matrix.sum_apply]
      have hMat : ∑ r : BusLabel B, ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T = 1 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
        have hI : ∑ r : BusLabel B, ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) = 1 := by
          ext ⟨x₁, l₁⟩ ⟨x₂, l₂⟩
          simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.single,
            Matrix.of_apply, Prod.mk.injEq]
          rw [Finset.sum_eq_single l₁]
          · by_cases hx : x₁ = x₂ <;> by_cases hl : l₁ = l₂ <;> simp [hx, hl]
          · intro r _ hr; simp [hr]
          · intro hm; exact (hm (Finset.mem_univ l₁)).elim
        rw [hI, Matrix.mul_one, hTU.1]
      rw [hMat]; simp [Matrix.one_apply]
    have hSwap : ∑ r : BusLabel B, ∑ p : Path, ∑ q : Path,
        ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i) =
        ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          (∑ r : BusLabel B, (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)) := by
      trans ∑ p : Path, ∑ r : BusLabel B, ∑ q : Path,
          ctx.ω.matrix p q * (ctx.Tᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single r r (1 : ℂ)) * ctx.T) (q, j) (p, i)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun q _ => by rw [← Finset.mul_sum]
    rw [hSwap]
    simp_rw [hSumM]
    by_cases hji : j = i
    · subst hji; simp only [and_true, ↓reduceIte]
      have hTr : ∑ p : Path, ctx.ω.matrix p p = 1 := ctx.ω.trace_one
      trans ∑ p : Path, ctx.ω.matrix p p
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_eq_single p]
        · simp
        · intro q _ hqp; simp [hqp]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      · exact hTr
    · simp [hji]
  -- Now prove `Commute (M r₁) (M r₂)` for ANY `r₁, r₂`!
  intro r₁ r₂
  by_cases hSame : SameHBlock H (colRep r₁) (colRep r₂)
  · by_cases hr12 : r₁ = r₂
    · subst hr12; exact Commute.refl _
    · -- Both `r₁, r₂` lie in `S := { r | SameHBlock H (colRep r) (colRep r₁) }`, whose card equals `E.card ≤ 2`!
      -- Since `r₁ ≠ r₂`, `S = {r₁, r₂}`, so `M r₁ + M r₂ = diagProj E`, hence `M r₁` and `M r₂` commute!
      let c := colRep r₁
      let S : Finset (BusLabel B) := Finset.univ.filter fun r => SameHBlock H (colRep r) c
      let E : Finset (BusLabel B) := Finset.univ.filter fun i => SameHBlock H i c
      have hE_le2 : E.card ≤ 2 := by
        by_cases hcA : IsActive H c
        · obtain ⟨c', hHcc'⟩ := hcA
          have hSub : E ⊆ ({c, c'} : Finset (BusLabel B)) := by
            intro i hi
            have hic := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_insert, Finset.mem_singleton]
            rcases hic with rfl | hHic
            · exact Or.inl rfl
            · exact Or.inr (hActiveDeg1 c i c' (hAdj_symm i c hHic) hHcc')
          exact (Finset.card_le_card hSub).trans Finset.card_le_two
        · have hSub : E ⊆ ({c} : Finset (BusLabel B)) := by
            intro i hi
            have hic := (Finset.mem_filter.mp hi).2
            simp only [Finset.mem_singleton]
            rcases hic with rfl | hHic
            · rfl
            · exact (hcA ⟨i, hAdj_symm i c hHic⟩).elim
          exact (Finset.card_le_card hSub).trans (by simp)
      have hPairSub : ({r₁, r₂} : Finset (BusLabel B)) ⊆ S := by
        intro r hr; simp only [Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hSame_symm _ _ hSame⟩
      have hS_eq : S = {r₁, r₂} := (Finset.eq_of_subset_of_card_le hPairSub (by
        rw [Finset.card_pair hr12, hCardEq c]; exact hE_le2)).symm
      -- On `E × E`, `M r₁ + M r₂ = diagProj E` (specifically `M r₂ = diagProj E - M r₁`):
      let P_E : BusMat B := Matrix.diagonal fun i => if i ∈ E then (1 : ℂ) else 0
      have hSumPE : compressedEffect ctx.ω.matrix ctx.T r₁ + compressedEffect ctx.ω.matrix ctx.T r₂ = P_E := by
        ext j i
        have h1 := congrFun (congrFun hSumOne j) i
        simp only [Matrix.sum_apply, Matrix.one_apply] at h1
        by_cases hjE : j ∈ E <;> by_cases hiE : i ∈ E
        · have hRest0 : ∀ r : BusLabel B, r ∉ S → compressedEffect ctx.ω.matrix ctx.T r j i = 0 := by
            intro r hr
            apply hM_supp
            intro ⟨hjr, _⟩
            exact hr (Finset.mem_filter.mpr ⟨Finset.mem_univ r,
              hSame_trans (colRep r) j c (hSame_symm j (colRep r) hjr) (Finset.mem_filter.mp hjE).2⟩)
          have hSub : ∑ r : BusLabel B, compressedEffect ctx.ω.matrix ctx.T r j i =
              compressedEffect ctx.ω.matrix ctx.T r₁ j i + compressedEffect ctx.ω.matrix ctx.T r₂ j i := by
            rw [← Finset.sum_subset (Finset.subset_univ S) (fun r _ hr => hRest0 r hr), hS_eq, Finset.sum_pair hr12]
          rw [hSub] at h1
          simp only [Matrix.add_apply, P_E, Matrix.diagonal_apply, hjE, ↓reduceIte]
          exact h1
        · have h10 : compressedEffect ctx.ω.matrix ctx.T r₁ j i = 0 :=
            hM_supp r₁ j i fun ⟨_, hi'⟩ => hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)
          have h20 : compressedEffect ctx.ω.matrix ctx.T r₂ j i = 0 :=
            hM_supp r₂ j i fun ⟨_, hi'⟩ => hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i,
              hSame_trans i (colRep r₂) c hi' (hSame_symm _ _ hSame)⟩)
          have hji : j ≠ i := fun h => hiE (h ▸ hjE)
          simp [P_E, hji, h10, h20]
        · have h10 : compressedEffect ctx.ω.matrix ctx.T r₁ j i = 0 :=
            hM_supp r₁ j i fun ⟨hj', _⟩ => hjE (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩)
          have h20 : compressedEffect ctx.ω.matrix ctx.T r₂ j i = 0 :=
            hM_supp r₂ j i fun ⟨hj', _⟩ => hjE (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              hSame_trans j (colRep r₂) c hj' (hSame_symm _ _ hSame)⟩)
          have hji : j ≠ i := fun h => hjE (h ▸ hiE)
          simp [P_E, hji, h10, h20]
        · have h10 : compressedEffect ctx.ω.matrix ctx.T r₁ j i = 0 :=
            hM_supp r₁ j i fun ⟨hj', _⟩ => hjE (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩)
          have h20 : compressedEffect ctx.ω.matrix ctx.T r₂ j i = 0 :=
            hM_supp r₂ j i fun ⟨hj', _⟩ => hjE (Finset.mem_filter.mpr ⟨Finset.mem_univ j,
              hSame_trans j (colRep r₂) c hj' (hSame_symm _ _ hSame)⟩)
          simp [P_E, Matrix.diagonal_apply, hjE, h10, h20]
      have hM1_PE : compressedEffect ctx.ω.matrix ctx.T r₁ * P_E = compressedEffect ctx.ω.matrix ctx.T r₁ ∧
          P_E * compressedEffect ctx.ω.matrix ctx.T r₁ = compressedEffect ctx.ω.matrix ctx.T r₁ := by
        constructor <;> ext j i
        · simp only [P_E, Matrix.mul_diagonal]
          by_cases hiE : i ∈ E
          · simp [hiE]
          · simp [hiE, hM_supp r₁ j i fun ⟨_, hi'⟩ => hiE (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi'⟩)]
        · simp only [P_E, Matrix.diagonal_mul]
          by_cases hjE : j ∈ E
          · simp [hjE]
          · simp [hjE, hM_supp r₁ j i fun ⟨hj', _⟩ => hjE (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj'⟩)]
      have hM2_eq : compressedEffect ctx.ω.matrix ctx.T r₂ = P_E - compressedEffect ctx.ω.matrix ctx.T r₁ :=
        eq_sub_of_add_eq' hSumPE
      rw [hM2_eq, Commute, SemiconjBy, Matrix.mul_sub, Matrix.sub_mul, hM1_PE.1, hM1_PE.2]
  · -- Disjoint supports: BOTH products are `0`!
    rw [Commute, SemiconjBy]; ext j i
    simp only [Matrix.mul_apply]
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
    · intro k _
      by_cases hk : SameHBlock H k (colRep r₂)
      · have h0 : compressedEffect ctx.ω.matrix ctx.T r₁ k i = 0 :=
          hM_supp r₁ k i fun ⟨hk1, _⟩ => hSame (hSame_trans (colRep r₁) k (colRep r₂) (hSame_symm _ _ hk1) hk)
        rw [h0, mul_zero]
      · have h0 : compressedEffect ctx.ω.matrix ctx.T r₂ j k = 0 := hM_supp r₂ j k fun ⟨_, hk2⟩ => hk hk2
        rw [h0, zero_mul]
    · intro k _
      by_cases hk : SameHBlock H k (colRep r₁)
      · have h0 : compressedEffect ctx.ω.matrix ctx.T r₂ k i = 0 :=
          hM_supp r₂ k i fun ⟨hk2, _⟩ => hSame (hSame_trans (colRep r₁) k (colRep r₂) (hSame_symm _ _ hk) hk2)
        rw [h0, mul_zero]
      · have h0 : compressedEffect ctx.ω.matrix ctx.T r₁ j k = 0 := hM_supp r₁ j k fun ⟨_, hk1⟩ => hk hk1
        rw [h0, zero_mul]

/-- **BRANCH A COMPLETE (`¬ IsSingleEdge H → False` on `NOCROSS_C1_OPRANK4_V2`):**
When `HasRawSliceRank4A ∧ HasRawSliceRank4B`, `H` has no cross-order entries, `ctx.T = localCircuit wordLetters`
with every letter and its adjoint in `ctx.G`, and `¬ IsSingleEdge H`, we obtain `False` unconditionally! -/
theorem branchA_false (ctx : QuantumContext B)
    (hR4A : HasRawSliceRank4A ctx.ω.matrix) (hR4B : HasRawSliceRank4B ctx.ω.matrix)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : BusLabel B, i.1 ≠ j.1 → H i j = 0)
    (hNotSE : ¬ IsSingleEdge H) : False := by
  have hFullA := hasFullAliceSliceSpan_of_rawSliceRank4A hR4A
  have hFullB := hasFullBobSliceSpan_of_rawSliceRank4B hR4B
  have hFullSw := ctx_swap_fullAliceSpan ctx hFullB
  have hKernSw := ctx_swap_kern ctx H hKern
  -- Helper: `PreservesDiag` and `PreservesHBlocks` are invariant under `swapWholeMatrix`!
  have hPD_swap : ∀ U : Gate B, PreservesDiag (swapWholeMatrix U) → PreservesDiag U := by
    intro U hPD ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r i₁ i₂ h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    exact hPD (b₁, a₁) (b₂, a₂) r i₁ i₂ h1 (b₃, a₃) (b₄, a₄) h2
  have hPB_swap : ∀ U : Gate B, PreservesHBlocks H (swapWholeMatrix U) → PreservesHBlocks H U := by
    intro U hPB ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    exact hPB (b₁, a₁) (b₂, a₂) r₁ r₂ i₁ i₂ hSr h1 (b₃, a₃) (b₄, a₄) h2
  have hSwapLiftB : ∀ h : SiteGate B, localLiftB h = swapWholeMatrix (localLiftA h) := fun h => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hSwapProd : ∀ h : SiteGate B,
      (∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
        (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧ (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
        ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
          localLiftA h ((a₁, b₁), r) ((a₂, b₂), i) = if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0) →
      (∀ r : BusLabel B, ∃ (π_r : BusLabel B) (A_r C_r : QMat),
        (A_rᴴ * A_r = 1 ∧ A_r * A_rᴴ = 1) ∧ (C_rᴴ * C_r = 1 ∧ C_r * C_rᴴ = 1) ∧
        ∀ (a₁ b₁ a₂ b₂ : Qubit) (i : BusLabel B),
          localLiftB h ((a₁, b₁), r) ((a₂, b₂), i) = if i = π_r then A_r a₁ a₂ * C_r b₁ b₂ else 0) := by
    intro h hP r
    obtain ⟨π_r, A_r, C_r, hAU, hCU, hEq⟩ := hP r
    refine ⟨π_r, C_r, A_r, hCU, hAU, fun a₁ b₁ a₂ b₂ i => ?_⟩
    rw [hSwapLiftB h]
    change localLiftA h ((b₁, a₁), r) ((b₂, a₂), i) = _
    rw [hEq b₁ a₁ b₂ a₂ i]; by_cases hi : i = π_r <;> simp [hi, mul_comm]
  -- Helper: `localCircuit` preserves `PreservesDiag` and `PreservesHBlocks`:
  have hCircDiag : ∀ w : List (LocalLetter B), (∀ l ∈ w, PreservesDiag l.toMatrix) → PreservesDiag (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesDiag_one
    | cons l tl ih =>
      intro hAll
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1]
      exact preservesDiag_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l List.mem_cons_self)
  have hCircBlocks : ∀ w : List (LocalLetter B),
      (∀ l ∈ w, PreservesHBlocks H l.toMatrix) → PreservesHBlocks H (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesHBlocks_one H
    | cons l tl ih =>
      intro hAll
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1]
      exact preservesHBlocks_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l List.mem_cons_self)
  -- Split on whether ANY letter in `wordLetters` has `alphaOff ≠ 0` on its adjoint:
  by_cases hExCne : ∃ l ∈ wordLetters,
      (∃ g : SiteGate B, l = .siteA g ∧ ∃ E₀ : QMat, alphaOff H gᴴ E₀ ≠ 0) ∨
      (∃ h : SiteGate B, l = .siteB h ∧ ∃ E₀ : QMat, alphaOff H hᴴ E₀ ≠ 0)
  · -- Some letter has `alphaOff H g₀ᴴ ≠ 0` (either `.siteA` or `.siteB`):
    obtain ⟨r₁, r₂, hNonComm⟩ := exists_noncommuting_compressedEffect_of_noCross_H ctx.ω.matrix ctx.T H hH hd hne hNoCross hKern
    rcases hExCne with ⟨l₀, hl₀Mem, ⟨g₀, rfl, hCne₀⟩ | ⟨h₀, rfl, hCne₀⟩⟩
    · -- `.siteA g₀`:
      have hg₀H : localLiftA g₀ᴴ ∈ ctx.G := by
        have h := (hLettersMem _ hl₀Mem).2
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using h
      obtain ⟨hDeg1, _, _⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g₀ᴴ hg₀H hCne₀
      have hAllBlocks : ∀ l ∈ wordLetters, PreservesHBlocks H l.toMatrix := by
        intro l hl
        cases l with
        | siteA g =>
          have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
          have hgH : localLiftA gᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
          by_cases hCg : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0
          · exact (popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g hg hCg).2.1
          · push_neg at hCg
            have hCgH : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := by
              by_contra h; push_neg at h
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE gᴴ hgH h
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCg E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hCgH).2
            exact monomial_preservesHBlocks_of_exists_C_ne_zero ctx hFullA H hH hd hne hKern g₀ᴴ hg₀H hCne₀
              (localLiftA g) hg (ctx.hG_unit _ hg) hP
        | siteB h =>
          have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
          have hhH : localLiftB hᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
          have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
          have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
          by_cases hCh : ∃ E₀ : QMat, alphaOff H h E₀ ≠ 0
          · have hPB := (popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hCh).2.1
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
          · push_neg at hCh
            have hChH : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE hᴴ hhHSw h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCh E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hChH).2
            exact monomial_preservesHBlocks_of_exists_C_ne_zero ctx hFullA H hH hd hne hKern g₀ᴴ hg₀H hCne₀
              (localLiftB h) hh (ctx.hG_unit _ hh) (hSwapProd h hP)
      have hTBlocks : PreservesHBlocks H ctx.T := hCirc ▸ hCircBlocks wordLetters hAllBlocks
      exact hNonComm (compressedEffect_commute_of_preservesHBlocks_deg1 ctx H hH hDeg1 hTBlocks r₁ r₂)
    · -- `.siteB h₀`: mirror via `ctx.swap`!
      have hh₀H : localLiftB h₀ᴴ ∈ ctx.G := by
        have h := (hLettersMem _ hl₀Mem).2
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using h
      have hh₀HSw : localLiftA h₀ᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h₀ᴴ hh₀H
      obtain ⟨hDeg1, _, _⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h₀ᴴ hh₀HSw hCne₀
      have hAllBlocks : ∀ l ∈ wordLetters, PreservesHBlocks H l.toMatrix := by
        intro l hl
        cases l with
        | siteA g =>
          have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
          have hgH : localLiftA gᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
          by_cases hCg : ∃ E₀ : QMat, alphaOff H g E₀ ≠ 0
          · exact (popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE g hg hCg).2.1
          · push_neg at hCg
            have hCgH : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx hFullA H hH hd hne hKern hNotSE gᴴ hgH h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCg E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hCgH).2
            have hgSw : localLiftB g ∈ ctx.swap.G := by
              change swapWholeMatrix (localLiftB g) ∈ ctx.G
              have hEq : swapWholeMatrix (localLiftB g) = localLiftA g := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
                simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
                  HeadlineShadowGQFTExclusion.localLiftB_apply]
              rw [hEq]; exact hg
            have hPB := monomial_preservesHBlocks_of_exists_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw h₀ᴴ hh₀HSw hCne₀
              (localLiftB g) hgSw (ctx.swap.hG_unit _ hgSw) (hSwapProd g hP)
            exact hPB_swap (localLiftA g) (by rw [← hSwapLiftB g]; exact hPB)
        | siteB h =>
          have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
          have hhH : localLiftB hᴴ ∈ ctx.G := by
            simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
          have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
          have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
          by_cases hCh : ∃ E₀ : QMat, alphaOff H h E₀ ≠ 0
          · have hPB := (popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hCh).2.1
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
          · push_neg at hCh
            have hChH : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := by
              by_contra h'; push_neg at h'
              obtain ⟨_, _, hE⟩ := popA_diag_and_blocks_of_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw hNotSE hᴴ hhHSw h'
              rw [Matrix.conjTranspose_conjTranspose] at hE
              obtain ⟨E₀, hE₀⟩ := hE; exact hE₀ (hCh E₀)
            have hP := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hChH).2
            have hPB := monomial_preservesHBlocks_of_exists_C_ne_zero ctx.swap hFullSw H hH hd hne hKernSw h₀ᴴ hh₀HSw hCne₀
              (localLiftA h) hhSw (ctx.swap.hG_unit _ hhSw) hP
            rw [LocalLetter.toMatrix, hSwapLiftB h]
            exact hPB_swap (swapWholeMatrix (localLiftA h)) (by
              have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
                ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
              rw [hInv]; exact hPB)
      have hTBlocks : PreservesHBlocks H ctx.T := hCirc ▸ hCircBlocks wordLetters hAllBlocks
      exact hNonComm (compressedEffect_commute_of_preservesHBlocks_deg1 ctx H hH hDeg1 hTBlocks r₁ r₂)
  · -- Every letter has `alphaOff H lᴴ = 0` ⇒ EVERY letter satisfies `PreservesDiag` ⇒ `PreservesDiag ctx.T` ⇒ contradiction!
    push_neg at hExCne
    have hAllDiag : ∀ l ∈ wordLetters, PreservesDiag l.toMatrix := by
      intro l hl
      cases l with
      | siteA g =>
        have hg : localLiftA g ∈ ctx.G := (hLettersMem _ hl).1
        have hgH : localLiftA gᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_conjTranspose] using (hLettersMem _ hl).2
        have hC0 : ∀ E₀ : QMat, alphaOff H gᴴ E₀ = 0 := (hExCne (.siteA g) hl).1 g rfl
        exact (preservesDiag_and_prod_of_C_zero_adj ctx hFullA H hH hd hne hKern hNotSE g hg hgH hC0).1
      | siteB h =>
        have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
        have hhH : localLiftB hᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
        have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
        have hhHSw : localLiftA hᴴ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx hᴴ hhH
        have hC0 : ∀ E₀ : QMat, alphaOff H hᴴ E₀ = 0 := (hExCne (.siteB h) hl).2 h rfl
        have hPD := (preservesDiag_and_prod_of_C_zero_adj ctx.swap hFullSw H hH hd hne hKernSw hNotSE h hhSw hhHSw hC0).1
        rw [LocalLetter.toMatrix, hSwapLiftB h]
        exact hPD_swap (swapWholeMatrix (localLiftA h)) (by
          have hInv : swapWholeMatrix (swapWholeMatrix (localLiftA h)) = localLiftA h := by
            ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
          rw [hInv]; exact hPD)
    have hTDiag : PreservesDiag ctx.T := hCirc ▸ hCircDiag wordLetters hAllDiag
    obtain ⟨r₁, r₂, hNonComm⟩ := exists_noncommuting_compressedEffect_of_noCross_H ctx.ω.matrix ctx.T H hH hd hne hNoCross hKern
    exact hNonComm (compressedEffect_commute_of_preservesDiag ctx hTDiag r₁ r₂)

end BranchA

/-! ## Section 4: Branch B (`IsSingleEdge H` ⇒ `PPT`) -/

section BranchB

private lemma kronecker_conjTranspose {m n p q : Type*} (A : CMatrix m n) (C : CMatrix p q) :
    (A ⊗ₖ C)ᴴ = Aᴴ ⊗ₖ Cᴴ := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul, mul_comm]

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A gate `U : Gate B` is **product bus-monomial in bus basis `O`** if conjugating the bus
register by `O` produces a bus-monomial gate whose every block is a product `A j ⊗ₖ C j`. -/
def IsBusMonomialInBasis (O : BusMat B) (U : Gate B) : Prop :=
  ∃ (σ : Equiv.Perm (BusLabel B)) (A C : BusLabel B → QMat),
    ∀ (a₁ b₁ a₂ b₂ : Qubit) (r j : BusLabel B),
      (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U * ((1 : CMatrix Path Path) ⊗ₖ O))
        ((a₁, b₁), r) ((a₂, b₂), j) =
        if r = σ j then A j a₁ a₂ * C j b₁ b₂ else 0

omit [Nonempty B] in
lemma isBusMonomialInBasis_one (O : BusMat B) (hOL : Oᴴ * O = 1) :
    IsBusMonomialInBasis O (1 : Gate B) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => 1, fun a₁ b₁ a₂ b₂ r j => ?_⟩
  rw [Matrix.mul_one]
  have hProd : ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * ((1 : CMatrix Path Path) ⊗ₖ O) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
  rw [hProd]
  by_cases hrj : r = j
  · subst hrj; by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [Matrix.one_apply, ha, hb]
  · simp [hrj]

omit [Nonempty B] in
lemma isBusMonomialInBasis_mul (O : BusMat B) (hOL : Oᴴ * O = 1) (hOR : O * Oᴴ = 1)
    {U₁ U₂ : Gate B} (h₁ : IsBusMonomialInBasis O U₁) (h₂ : IsBusMonomialInBasis O U₂) :
    IsBusMonomialInBasis O (U₁ * U₂) := by
  obtain ⟨σ₁, A₁, C₁, hU₁⟩ := h₁
  obtain ⟨σ₂, A₂, C₂, hU₂⟩ := h₂
  refine ⟨σ₂.trans σ₁, fun j => A₁ (σ₂ j) * A₂ j, fun j => C₁ (σ₂ j) * C₂ j, fun a₁ b₁ a₂ b₂ r j => ?_⟩
  have hOO : ((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) = 1 := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
  have hAssoc : ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * (U₁ * U₂) * ((1 : CMatrix Path Path) ⊗ₖ O) =
      (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U₁ * ((1 : CMatrix Path Path) ⊗ₖ O)) *
      (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U₂ * ((1 : CMatrix Path Path) ⊗ₖ O)) := by
    calc _ = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U₁ * (1 * U₂) * ((1 : CMatrix Path Path) ⊗ₖ O) := by
            rw [Matrix.one_mul]; simp [Matrix.mul_assoc]
      _ = ((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U₁ *
            ((((1 : CMatrix Path Path) ⊗ₖ O) * ((1 : CMatrix Path Path) ⊗ₖ Oᴴ)) * U₂) *
            ((1 : CMatrix Path Path) ⊗ₖ O) := by rw [hOO]
      _ = _ := by simp [Matrix.mul_assoc]
  have _ := hOL
  rw [hAssoc, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  trans ∑ x : Qubit, ∑ y : Qubit,
      (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * U₁ * ((1 : CMatrix Path Path) ⊗ₖ O)) ((a₁, b₁), r) ((x, y), σ₂ j) *
      (A₂ j x a₂ * C₂ j y b₂)
  · refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single (σ₂ j)]
    · rw [hU₂ x y a₂ b₂ (σ₂ j) j]; simp
    · intro k _ hk; rw [hU₂ x y a₂ b₂ k j]; simp [hk]
    · intro hm; exact (hm (Finset.mem_univ (σ₂ j))).elim
  · simp_rw [hU₁ a₁ b₁ _ _ r (σ₂ j)]
    by_cases hr : r = σ₁ (σ₂ j)
    · simp only [Equiv.trans_apply, hr, ↓reduceIte, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
    · simp only [Equiv.trans_apply, hr, ↓reduceIte, zero_mul, Finset.sum_const_zero]

omit [Nonempty B] in
lemma isBusMonomialInBasis_localCircuit (O : BusMat B) (hOL : Oᴴ * O = 1) (hOR : O * Oᴴ = 1)
    (w : List (LocalLetter B)) (hAll : ∀ l ∈ w, IsBusMonomialInBasis O l.toMatrix) :
    IsBusMonomialInBasis O (localCircuit w) := by
  induction w with
  | nil => exact isBusMonomialInBasis_one O hOL
  | cons l tl ih =>
    have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
    rw [h1]
    exact isBusMonomialInBasis_mul O hOL hOR
      (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
      (hAll l List.mem_cons_self)

/-- If `ctx.T` is product bus-monomial in some unitary bus basis `O`, then `terminalMatter ctx ρ.matrix`
is a convex combination of local product conjugations `(A j ⊗ C j) ω (A j ⊗ C j)ᴴ`, hence PPT! -/
lemma ppt_of_isBusMonomialInBasis (ctx : QuantumContext B) (O : BusMat B)
    (hOL : Oᴴ * O = 1) (hOR : O * Oᴴ = 1)
    (hMono : IsBusMonomialInBasis O ctx.T) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  obtain ⟨σ, A, C, hT_O⟩ := hMono
  let U_O : Gate B := (1 : CMatrix Path Path) ⊗ₖ O
  let T_O : Gate B := U_Oᴴ * ctx.T * U_O
  let rho_O : BusMat B := Oᴴ * ρ.matrix * O
  have hU_OL : U_Oᴴ * U_O = 1 := by
    simp only [U_O, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
  have hU_OR : U_O * U_Oᴴ = 1 := by
    simp only [U_O, kronecker_conjTranspose, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
  have hT_O_eq : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r j : BusLabel B),
      T_O ((a₁, b₁), r) ((a₂, b₂), j) = if r = σ j then A j a₁ a₂ * C j b₁ b₂ else 0 := by
    intro a₁ b₁ a₂ b₂ r j
    have h1 : U_Oᴴ = (1 : CMatrix Path Path) ⊗ₖ Oᴴ := by
      simp [U_O, kronecker_conjTranspose]
    simpa [T_O, U_O, h1] using hT_O a₁ b₁ a₂ b₂ r j
  -- Step 1: `terminalMatter ctx ρ.matrix = partialTraceRight (T_O * (ω ⊗ rho_O) * T_Oᴴ)` (since `1 ⊗ O` cancels in `partialTraceRight`)!
  have hTermEq : terminalMatter ctx ρ.matrix = partialTraceRight (T_O * (ctx.ω.matrix ⊗ₖ rho_O) * T_Oᴴ) := by
    have hConj : T_O * (ctx.ω.matrix ⊗ₖ rho_O) * T_Oᴴ = U_Oᴴ * (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) * U_O := by
      have hK : ctx.ω.matrix ⊗ₖ rho_O = U_Oᴴ * (ctx.ω.matrix ⊗ₖ ρ.matrix) * U_O := by
        simp only [U_O, rho_O, kronecker_conjTranspose, Matrix.conjTranspose_one,
          ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      calc T_O * (ctx.ω.matrix ⊗ₖ rho_O) * T_Oᴴ
          = (U_Oᴴ * ctx.T * U_O) * (U_Oᴴ * (ctx.ω.matrix ⊗ₖ ρ.matrix) * U_O) * (U_Oᴴ * ctx.Tᴴ * U_O) := by
              simp [T_O, hK, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = U_Oᴴ * ctx.T * (U_O * U_Oᴴ) * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (U_O * U_Oᴴ) * ctx.Tᴴ * U_O := by
              simp [Matrix.mul_assoc]
        _ = U_Oᴴ * (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) * U_O := by
              rw [hU_OR]; simp [Matrix.mul_assoc]
    rw [terminalMatter, hConj]
    set Z : Gate B := ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ
    ext p q
    simp only [partialTraceRight, U_O, Matrix.mul_apply, kronecker_conjTranspose,
      Matrix.conjTranspose_one, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B)]
    have hIn : ∀ (r : BusLabel B) (y : Path) (l : BusLabel B),
        (∑ x : Path, ∑ k : BusLabel B,
          (if p = x then (1 : ℂ) else 0) * star (O k r) * Z (x, k) (y, l)) =
        ∑ k : BusLabel B, star (O k r) * Z (p, k) (y, l) := fun r y l => by
      rw [Finset.sum_eq_single p]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    simp_rw [hIn]
    have hIn2 : ∀ r : BusLabel B,
        (∑ y : Path, ∑ l : BusLabel B,
          (∑ k : BusLabel B, star (O k r) * Z (p, k) (y, l)) * ((if y = q then (1 : ℂ) else 0) * O l r)) =
        ∑ k : BusLabel B, ∑ l : BusLabel B, (O l r * star (O k r)) * Z (p, k) (q, l) := fun r => by
      rw [Finset.sum_eq_single q]
      · simp only [↓reduceIte, one_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
    simp_rw [hIn2]
    symm
    trans ∑ k : BusLabel B, ∑ l : BusLabel B, (∑ r : BusLabel B, O l r * star (O k r)) * Z (p, k) (q, l)
    · trans ∑ k : BusLabel B, ∑ r : BusLabel B, ∑ l : BusLabel B, (O l r * star (O k r)) * Z (p, k) (q, l)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun l _ => by rw [Finset.sum_mul]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · have hO1 : ∑ r : BusLabel B, O k r * star (O k r) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR k) k
        rw [hO1, one_mul]
      · intro l _ hl
        have hO0 : ∑ r : BusLabel B, O l r * star (O k r) = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hl] using congrFun (congrFun hOR l) k
        rw [hO0, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ k)).elim
  -- Step 2: Expand `partialTraceRight (T_O * (ω ⊗ rho_O) * T_Oᴴ) = ∑ j, (rho_O j j).re • ((A j ⊗ C j) * ω * (A j ⊗ C j)ᴴ)`!
  have hrho_O_psd : rho_O.PosSemidef := by
    have h1 := ρ.positive.mul_mul_conjTranspose_same Oᴴ
    simpa [rho_O] using h1
  have hrho_O_diag : ∀ j : BusLabel B, 0 ≤ (rho_O j j).re ∧ rho_O j j = ((rho_O j j).re : ℂ) := fun j => by
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hrho_O_psd).2 (Pi.single j (1 : ℂ))
    have hVal : star (Pi.single j (1 : ℂ)) ⬝ᵥ rho_O *ᵥ Pi.single j (1 : ℂ) = rho_O j j := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [hVal] at hq
    have hH : star (rho_O j j) = rho_O j j := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hrho_O_psd.isHermitian.eq j) j
    have hIm : (rho_O j j).im = 0 := by
      have h := congrArg Complex.im hH; simp at h; linarith
    refine ⟨?_, ?_⟩
    · exact (Complex.le_def.mp hq).1
    · apply Complex.ext <;> simp [hIm]
  have hDecomp : partialTraceRight (T_O * (ctx.ω.matrix ⊗ₖ rho_O) * T_Oᴴ) =
      ∑ j : BusLabel B, (rho_O j j).re • ((A j ⊗ₖ C j) * ctx.ω.matrix * (A j ⊗ₖ C j)ᴴ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [partialTraceRight, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
    rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
        (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
          T_O ((a₁, b₁), σ j) ((x₁, x₂), k) * (ctx.ω.matrix (x₁, x₂) (y₁, y₂) * rho_O k l)) =
        ∑ x₁ : Qubit, ∑ x₂ : Qubit, (A j a₁ x₁ * C j b₁ x₂) * ctx.ω.matrix (x₁, x₂) (y₁, y₂) * rho_O j l := by
      intro y₁ y₂ l
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [hT_O_eq a₁ b₁ x₁ x₂ (σ j) j]; simp [mul_assoc]
      · intro k _ hk; rw [hT_O_eq a₁ b₁ x₁ x₂ (σ j) k]
        have hne : σ j ≠ σ k := fun h => hk (σ.injective h).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    simp_rw [hS1]
    trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
        (∑ x₁ : Qubit, ∑ x₂ : Qubit, (A j a₁ x₁ * C j b₁ x₂) * ctx.ω.matrix (x₁, x₂) (y₁, y₂) * rho_O j j) *
        star (A j a₂ y₁ * C j b₂ y₂)
    · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
      rw [Finset.sum_eq_single j]
      · rw [hT_O_eq a₂ b₂ y₁ y₂ (σ j) j]; simp
      · intro l _ hl; rw [hT_O_eq a₂ b₂ y₁ y₂ (σ j) l]
        have hne : σ j ≠ σ l := fun h => hl (σ.injective h).symm
        simp [hne]
      · intro hm; exact (hm (Finset.mem_univ j)).elim
    · rw [← (hrho_O_diag j).2, Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y₂ _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum, star_mul]
      refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
  -- Step 3: Each term `(A j ⊗ C j) * ω * (A j ⊗ C j)ᴴ` is PPT because `ω` is separable (`ctx.hSep`)!
  rw [hTermEq, hDecomp]
  have hPT_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matter),
      Classification.partialTranspose (∑ i ∈ s, f i) = ∑ i ∈ s, Classification.partialTranspose (f i) := by
    intro ι s f; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Classification.partialTranspose, Matrix.sum_apply]
  have hPT_smul : ∀ (r : ℝ) (M : Matter),
      Classification.partialTranspose (r • M) = r • Classification.partialTranspose M := by
    intro r M; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Classification.partialTranspose, Matrix.smul_apply]
  have hPSD_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Matter),
      (∀ i ∈ s, (f i).PosSemidef) → (∑ i ∈ s, f i).PosSemidef := by
    intro ι s f hf
    induction s using Finset.cons_induction with
    | empty => simpa using Matrix.PosSemidef.zero
    | cons a s ha ih =>
      rw [Finset.sum_cons]
      exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi => hf i (Finset.mem_cons_of_mem hi))
  rw [hPT_sum]
  refine hPSD_sum Finset.univ _ fun j _ => ?_
  rw [hPT_smul]
  refine Matrix.PosSemidef.smul ?_ (hrho_O_diag j).1
  obtain ⟨n, p, α, β, hp, _, hω⟩ := ctx.hSep
  rw [hω, Matrix.mul_sum, Matrix.sum_mul, hPT_sum]
  refine hPSD_sum Finset.univ _ fun i _ => ?_
  have h1 : (A j ⊗ₖ C j) * (p i • ((α i).matrix ⊗ₖ (β i).matrix)) * (A j ⊗ₖ C j)ᴴ =
      p i • ((A j * (α i).matrix * (A j)ᴴ) ⊗ₖ (C j * (β i).matrix * (C j)ᴴ)) := by
    have hSc : ∀ (r : ℝ) (M : Matter), r • M = ((r : ℝ) : ℂ) • M := fun r M => by
      ext x y; simp [Complex.real_smul]
    rw [hSc, hSc, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    rw [kronecker_conjTranspose, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  rw [h1, hPT_smul]
  refine Matrix.PosSemidef.smul ?_ (hp i)
  have hPTk : Classification.partialTranspose ((A j * (α i).matrix * (A j)ᴴ) ⊗ₖ (C j * (β i).matrix * (C j)ᴴ)) =
      (A j * (α i).matrix * (A j)ᴴ) ⊗ₖ (C j * (β i).matrix * (C j)ᴴ)ᵀ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  rw [hPTk]
  exact ((α i).positive.mul_mul_conjTranspose_same (A j)).kronecker
    ((β i).positive.mul_mul_conjTranspose_same (C j)).transpose

/-- Swapping Alice and Bob preserves PPT of the terminal matter state. -/
lemma ppt_of_swap_ppt (ctx : QuantumContext B) (ρ : Density (BusLabel B))
    (hSw : (Classification.partialTranspose (terminalMatter ctx.swap ρ.matrix)).PosSemidef) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hTermSw : terminalMatter ctx.swap ρ.matrix = swapPathMatrix (terminalMatter ctx ρ.matrix) := by
    have hK : swapPathMatrix ctx.ω.matrix ⊗ₖ ρ.matrix = swapWholeMatrix (ctx.ω.matrix ⊗ₖ ρ.matrix) := by
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩; rfl
    have hConj : ctx.swap.T * (ctx.swap.ω.matrix ⊗ₖ ρ.matrix) * ctx.swap.Tᴴ =
        swapWholeMatrix (ctx.T * (ctx.ω.matrix ⊗ₖ ρ.matrix) * ctx.Tᴴ) := by
      change swapWholeMatrix ctx.T * (swapPathMatrix ctx.ω.matrix ⊗ₖ ρ.matrix) * (swapWholeMatrix ctx.T)ᴴ = _
      rw [hK, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    rw [terminalMatter, terminalMatter, hConj]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; rfl
  rw [hTermSw] at hSw
  have hEq : (Classification.partialTranspose (terminalMatter ctx ρ.matrix))ᵀ =
      (Classification.partialTranspose (swapPathMatrix (terminalMatter ctx ρ.matrix))).submatrix
        Prod.swap Prod.swap := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    rfl
  have hT_psd : (Classification.partialTranspose (terminalMatter ctx ρ.matrix))ᵀ.PosSemidef := by
    rw [hEq]; exact hSw.submatrix Prod.swap
  simpa using hT_psd.transpose

/-- **Subbranch B1 (`IsSingleEdge H` + no letter maps inactive into `{u, v}` ⇒ `False`):**
If `H` is a single edge `{u, v}` and NO letter maps any inactive `a ∉ {u, v}` into `{u, v}`,
then EVERY letter satisfies `PreservesHBlocks H l.toMatrix`, so `PreservesHBlocks H ctx.T`,
contradicting `exists_noncommuting_compressedEffect_of_noCross_H` via `compressedEffect_commute_of_preservesHBlocks_deg1`. -/
lemma branchB1_false (ctx : QuantumContext B)
    (hFullA : HasFullAliceSliceSpan ctx.ω.matrix) (hFullB : HasFullBobSliceSpan ctx.ω.matrix)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : BusLabel B, i.1 ≠ j.1 → H i j = 0)
    (u v : BusLabel B) (huv : u ≠ v) (hHuv : H u v ≠ 0)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (hNoInactToUV : ∀ l ∈ wordLetters, ∀ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) → a ≠ u → a ≠ v → l.toMatrix (x, r) (y, a) = 0) : False := by
  have hHvu : H v u ≠ 0 := by
    have hS : H v u = star (H u v) := by
      simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
    rw [hS]; exact star_ne_zero.mpr hHuv
  have hActiveDeg1 : ∀ x y z : BusLabel B, H x y ≠ 0 → H x z ≠ 0 → y = z := by
    intro x y z h1 h2
    rcases hSE x y h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hSE _ z h2 with ⟨h3, rfl⟩ | ⟨h3, rfl⟩
    · rfl
    · exact (huv h3).elim
    · exact (huv h3.symm).elim
    · rfl
  -- Helper: any `.siteA` gate `g` (`localLiftA g ∈ ctx.G ∧ (localLiftA g)ᴴ ∈ ctx.G`) that does not map
  -- any inactive `a ∉ {u, v}` into `{u, v}` satisfies `PreservesHBlocks H (localLiftA g)`!
  have hSiteA_blocks : ∀ (ctx' : QuantumContext B),
      HasFullAliceSliceSpan ctx'.ω.matrix →
      (∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      ∀ g : SiteGate B, localLiftA g ∈ ctx'.G → (localLiftA g)ᴴ ∈ ctx'.G →
      (∀ (x y : Path) (r a : BusLabel B), (r = u ∨ r = v) → a ≠ u → a ≠ v → localLiftA g (x, r) (y, a) = 0) →
      PreservesHBlocks H (localLiftA g) := by
    intro ctx' hFull' hKern' g hg hgH hNoUV
    have hgU := localLiftA_unitary_pair ctx' g hg
    let Inact : Finset (BusLabel B) := Finset.univ.filter fun i => i ≠ u ∧ i ≠ v
    have hInact_iff : ∀ a : BusLabel B, a ∈ Inact ↔ (a ≠ u ∧ a ≠ v) := fun a => by
      simp [Inact]
    have hInact_H0 : ∀ a ∈ Inact, ∀ b : BusLabel B, H a b = 0 := by
      intro a ha b
      by_contra h0
      have ⟨hau, hav⟩ := (hInact_iff a).mp ha
      rcases hSE a b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact hau rfl
      · exact hav rfl
    -- For every `a ∈ Inact`, `#225` gives a single target row `π a ∈ Inact` with a unitary block `W a`:
    have hColEx : ∀ a : BusLabel B, a ∈ Inact →
        ∃ (π_a : BusLabel B) (W_a : QMat), π_a ∈ Inact ∧ W_aᴴ * W_a = 1 ∧ W_a * W_aᴴ = 1 ∧
          ∀ (p q : Qubit) (r : BusLabel B), g (p, r) (q, a) = if r = π_a then W_a p q else 0 := by
      intro a ha
      obtain ⟨hau, hav⟩ := (hInact_iff a).mp ha
      obtain ⟨va, Wa, hvaU, hWaL, hFac, hClique⟩ :=
        HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceA_inactive_product_and_clique ctx' hFull' H hH hKern' g hg hgH a (hInact_H0 a ha)
      have hWaR : Wa * Waᴴ = 1 := mul_eq_one_comm.mp hWaL
      have hva_uv : va u = 0 ∧ va v = 0 := by
        have hWa_ne : ∃ p q : Qubit, Wa p q ≠ 0 := by
          by_contra h; push_neg at h
          have hZ : Wa = 0 := by ext p q; exact h p q
          rw [hZ, Matrix.zero_mul] at hWaR; exact zero_ne_one (congrFun (congrFun hWaR 0) 0)
        obtain ⟨p₀, q₀, hWpq⟩ := hWa_ne
        constructor
        · have h0 := hNoUV (p₀, 0) (q₀, 0) u a (Or.inl rfl) hau hav
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, ↓reduceIte, one_mul, hFac] at h0
          exact (mul_eq_zero.mp h0).resolve_right hWpq
        · have h0 := hNoUV (p₀, 0) (q₀, 0) v a (Or.inr rfl) hau hav
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, ↓reduceIte, one_mul, hFac] at h0
          exact (mul_eq_zero.mp h0).resolve_right hWpq
      obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, va r ≠ 0 := by
        by_contra h; push_neg at h
        have h0 : star va ⬝ᵥ va = 0 := Finset.sum_eq_zero fun r _ => by simp [h r]
        rw [h0] at hvaU; exact zero_ne_one hvaU
      have hr₀_in : r₀ ∈ Inact := (hInact_iff r₀).mpr ⟨fun h => hr₀ (h ▸ hva_uv.1), fun h => hr₀ (h ▸ hva_uv.2)⟩
      have hva_zero : ∀ r : BusLabel B, r ≠ r₀ → va r = 0 := fun r hr => by
        rcases hClique r r₀ hr (by
          have hSym : H r r₀ = star (H r₀ r) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq r) r₀).symm
          rw [hSym, hInact_H0 r₀ hr₀_in r, star_zero]) with h1 | h2
        · exact h1
        · exact (hr₀ h2).elim
      have hva_unit : star (va r₀) * va r₀ = 1 := by
        simp only [dotProduct, Pi.star_apply] at hvaU
        rw [Finset.sum_eq_single r₀] at hvaU
        · exact hvaU
        · intro r _ hr; simp [hva_zero r hr]
        · intro hm; exact (hm (Finset.mem_univ r₀)).elim
      refine ⟨r₀, va r₀ • Wa, hr₀_in, ?_, ?_, ?_⟩
      · calc (va r₀ • Wa)ᴴ * (va r₀ • Wa) = (star (va r₀) * va r₀) • (Waᴴ * Wa) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [hva_unit, hWaL, one_smul]
      · calc (va r₀ • Wa) * (va r₀ • Wa)ᴴ = (va r₀ * star (va r₀)) • (Wa * Waᴴ) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [mul_comm, hva_unit, hWaR, one_smul]
      · intro p q r
        rw [hFac p q r]
        by_cases hr : r = r₀
        · subst hr; simp [Matrix.smul_apply]
        · simp [hr, hva_zero r hr]
    let π : BusLabel B → BusLabel B := fun a => if ha : a ∈ Inact then Classical.choose (hColEx a ha) else a
    have hπ_in : ∀ a ∈ Inact, π a ∈ Inact := fun a ha => by
      simp only [π, dif_pos ha]; exact (Classical.choose_spec (hColEx a ha)).choose_spec.1
    have hπ_inj : Set.InjOn π (Inact : Set (BusLabel B)) := by
      intro a₁ ha₁ a₂ ha₂ hEq
      by_contra hne12
      have ha₁' : a₁ ∈ Inact := ha₁
      have ha₂' : a₂ ∈ Inact := ha₂
      simp only [π, dif_pos ha₁', dif_pos ha₂'] at hEq
      obtain ⟨hπ1, hW1L, hW1R, hG1⟩ := (Classical.choose_spec (hColEx a₁ ha₁')).choose_spec
      obtain ⟨hπ2, hW2L, hW2R, hG2⟩ := (Classical.choose_spec (hColEx a₂ ha₂')).choose_spec
      let W₁ := (Classical.choose_spec (hColEx a₁ ha₁')).choose
      let W₂ := (Classical.choose_spec (hColEx a₂ ha₂')).choose
      have hOrth : W₁ᴴ * W₂ = 0 := by
        ext p q
        have h0 := congrFun (congrFun hgU.1 (p, a₁)) (q, a₂)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          hne12, and_false, ↓reduceIte,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
        rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single (Classical.choose (hColEx a₁ ha₁'))]
        · rw [hG1 x p (Classical.choose (hColEx a₁ ha₁')), hG2 x q (Classical.choose (hColEx a₁ ha₁')),
            if_pos rfl, if_pos hEq]; rfl
        · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      have h1 : (W₁ᴴ * W₂) * (W₂ᴴ * W₁) = 1 := by
        calc _ = W₁ᴴ * (W₂ * W₂ᴴ) * W₁ := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [hW2R, Matrix.mul_one, hW1L]
      rw [hOrth, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
    have hπ_surj : Set.SurjOn π (Inact : Set (BusLabel B)) (Inact : Set (BusLabel B)) :=
      Finset.surjOn_of_injOn_of_card_le π (fun a ha => hπ_in a ha) hπ_inj le_rfl
    -- Therefore EVERY inactive row `r ∈ Inact` is supported ONLY on its unique preimage `a ∈ Inact`!
    have hInactRow : ∀ r ∈ Inact, ∃ a ∈ Inact, ∀ (p q : Qubit) (i : BusLabel B), i ≠ a → g (p, r) (q, i) = 0 := by
      intro r hr
      obtain ⟨a, ha, hπa⟩ := hπ_surj hr
      have ha' : a ∈ Inact := ha
      refine ⟨a, ha', fun p q i hia => ?_⟩
      have hπa' : Classical.choose (hColEx a ha') = r := by simpa [π, dif_pos ha'] using hπa
      obtain ⟨_, _, hWaR, hGa⟩ := (Classical.choose_spec (hColEx a ha')).choose_spec
      let Wa := (Classical.choose_spec (hColEx a ha')).choose
      have hSum1 : ∑ q' : Qubit, Complex.normSq (g (p, r) (q', a)) = 1 := by
        have h1 := congrFun (congrFun hWaR p) p
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ q', (Wa p q' * star (Wa p q')).re = Complex.normSq (Wa p q') := fun q' => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        have hW : ∑ q' : Qubit, Complex.normSq (Wa p q') = 1 := by simpa [Complex.re_sum, hT] using hRe
        rw [← hW]; refine Finset.sum_congr rfl fun q' _ => by rw [hGa p q' r, if_pos hπa'.symm]
      have hRow1 : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (g (p, r) (q', k)) = 1 := by
        have h1 := congrFun (congrFun hgU.2 (p, r)) (p, r)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
        have hRe := congrArg Complex.re h1
        have hT : ∀ (q' : Qubit) (k : BusLabel B), (g (p, r) (q', k) * star (g (p, r) (q', k))).re =
            Complex.normSq (g (p, r) (q', k)) := fun q' k => by
          rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
        simpa [Complex.re_sum, hT] using hRe
      have hRest0 : ∑ q' : Qubit, ∑ k : BusLabel B,
          (if k = a then 0 else Complex.normSq (g (p, r) (q', k))) = 0 := by
        have hSplit : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (g (p, r) (q', k)) =
            (∑ q' : Qubit, Complex.normSq (g (p, r) (q', a))) +
            (∑ q' : Qubit, ∑ k : BusLabel B, if k = a then 0 else Complex.normSq (g (p, r) (q', k))) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun q' _ => ?_
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
          congr 1
          rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
        linarith
      have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Finset.sum_nonneg fun k _ => by
        by_cases hk : k = a <;> simp [hk, Complex.normSq_nonneg])).mp hRest0 q (Finset.mem_univ q)
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
        by_cases hk : k = a <;> simp [hk, Complex.normSq_nonneg])).mp h0 i (Finset.mem_univ i)
      simp only [hia, ↓reduceIte] at h1
      exact Complex.normSq_eq_zero.mp h1
    -- Assemble `PreservesHBlocks H (localLiftA g)`:
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
    have hg1 : g (a₁, r₁) (a₂, i₁) ≠ 0 := by
      intro h0; apply h1; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
    have hg2 : g (a₃, r₂) (a₄, i₂) ≠ 0 := by
      intro h0; apply h2; simp [HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
    by_cases hr1 : r₁ = u ∨ r₁ = v
    · have hr2 : r₂ = u ∨ r₂ = v := by
        rcases hSr with rfl | hH12
        · exact hr1
        · rcases hSE r₁ r₂ hH12 with ⟨_, rfl⟩ | ⟨_, rfl⟩
          · exact Or.inr rfl
          · exact Or.inl rfl
      have hi1 : i₁ = u ∨ i₁ = v := by
        by_contra hni; push_neg at hni
        exact h1 (hNoUV (a₁, b₁) (a₂, b₂) r₁ i₁ hr1 hni.1 hni.2)
      have hi2 : i₂ = u ∨ i₂ = v := by
        by_contra hni; push_neg at hni
        exact h2 (hNoUV (a₃, b₃) (a₄, b₄) r₂ i₂ hr2 hni.1 hni.2)
      rcases hi1 with rfl | rfl <;> rcases hi2 with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr hHuv
      · exact Or.inr hHvu
      · exact Or.inl rfl
    · push_neg at hr1
      have hr1_in : r₁ ∈ Inact := (hInact_iff r₁).mpr hr1
      have hr12 : r₁ = r₂ := by
        rcases hSr with rfl | hH12
        · rfl
        · exact (hH12 (hInact_H0 r₁ hr1_in r₂)).elim
      subst hr12
      obtain ⟨a, _, ha_only⟩ := hInactRow r₁ hr1_in
      have hi1 : i₁ = a := by by_contra hne1; exact hg1 (ha_only a₁ a₂ i₁ hne1)
      have hi2 : i₂ = a := by by_contra hne2; exact hg2 (ha_only a₃ a₄ i₂ hne2)
      exact Or.inl (hi1.trans hi2.symm)
  -- Apply `hSiteA_blocks` to every letter in `wordLetters` (and via `ctx.swap` for `.siteB`):
  have hFullSw := ctx_swap_fullAliceSpan ctx hFullB
  have hKernSw := ctx_swap_kern ctx H hKern
  have hSwapLiftB : ∀ h : SiteGate B, localLiftB h = swapWholeMatrix (localLiftA h) := fun h => by
    ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
    simp [swapWholeMatrix, swapWholeEquiv, HeadlineShadowGQFTExclusion.localLiftA_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply]
  have hAllBlocks : ∀ l ∈ wordLetters, PreservesHBlocks H l.toMatrix := by
    intro l hl
    cases l with
    | siteA g =>
      exact hSiteA_blocks ctx hFullA hKern g (hLettersMem _ hl).1 (hLettersMem _ hl).2
        (hNoInactToUV (.siteA g) hl)
    | siteB h =>
      have hh : localLiftB h ∈ ctx.G := (hLettersMem _ hl).1
      have hhH : localLiftB hᴴ ∈ ctx.G := by
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl).2
      have hhSw : localLiftA h ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h hh
      have hhHSw : (localLiftA h)ᴴ ∈ ctx.swap.G := by
        rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx_swap_liftA_mem ctx hᴴ hhH
      have hPB := hSiteA_blocks ctx.swap hFullSw hKernSw h hhSw hhHSw (fun ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r a hr hau hav => by
        have h0 := hNoInactToUV (.siteB h) hl (b₁, a₁) (b₂, a₂) r a hr hau hav
        simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply] using h0)
      intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ r₁ r₂ i₁ i₂ hSr h1 ⟨a₃, b₃⟩ ⟨a₄, b₄⟩ h2
      exact hPB (b₁, a₁) (b₂, a₂) r₁ r₂ i₁ i₂ hSr
        (by simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply] using h1)
        (b₃, a₃) (b₄, a₄)
        (by simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply] using h2)
  have hCircBlocks : ∀ w : List (LocalLetter B),
      (∀ l ∈ w, PreservesHBlocks H l.toMatrix) → PreservesHBlocks H (localCircuit w) := by
    intro w; induction w with
    | nil => intro _; exact preservesHBlocks_one H
    | cons l tl ih =>
      intro hAll
      have h1 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
      rw [h1]
      exact preservesHBlocks_mul (ih fun x hx => hAll x (List.mem_cons_of_mem _ hx))
        (hAll l List.mem_cons_self)
  have hTBlocks : PreservesHBlocks H ctx.T := hCirc ▸ hCircBlocks wordLetters hAllBlocks
  obtain ⟨r₁, r₂, hNonComm⟩ := exists_noncommuting_compressedEffect_of_noCross_H ctx.ω.matrix ctx.T H hH hd hne hNoCross hKern
  exact hNonComm (compressedEffect_commute_of_preservesHBlocks_deg1 ctx H hH hActiveDeg1 hTBlocks r₁ r₂)

/-- Construct the explicit unitary bus basis `O` completing `w₀` (unit vector supported in `{u, v}`)
to an orthonormal basis `{w₀, w₁}` of `ℂ^{u,v}` and identity on `M \ {u, v}`. -/
def singleEdgeBasisO (u v : BusLabel B) (w₀ : BusLabel B → ℂ) : BusMat B :=
  fun r j =>
    if j = u then w₀ r
    else if j = v then (if r = u then -star (w₀ v) else if r = v then star (w₀ u) else 0)
    else if r = j then 1 else 0

omit [Nonempty B] in
lemma singleEdgeBasisO_unitary (u v : BusLabel B) (huv : u ≠ v) (w₀ : BusLabel B → ℂ)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0) :
    (singleEdgeBasisO u v w₀)ᴴ * singleEdgeBasisO u v w₀ = 1 ∧
    singleEdgeBasisO u v w₀ * (singleEdgeBasisO u v w₀)ᴴ = 1 := by
  have hNorm2 : star (w₀ u) * w₀ u + star (w₀ v) * w₀ v = 1 := by
    simp only [dotProduct, Pi.star_apply] at hw₀_unit
    rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv] at hw₀_unit
    · exact hw₀_unit
    · intro k _ hk
      have hku : k ≠ u := fun h => hk (by simp [h])
      have hkv : k ≠ v := fun h => hk (by simp [h])
      simp [hw₀_supp k hku hkv]
  have hL : (singleEdgeBasisO u v w₀)ᴴ * singleEdgeBasisO u v w₀ = 1 := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, singleEdgeBasisO]
    by_cases hiu : i = u <;> by_cases hju : j = u
    · subst i; subst j; simp only [↓reduceIte]
      simpa [dotProduct, Pi.star_apply] using hw₀_unit
    · subst i
      by_cases hjv : j = v
      · subst j; simp only [hju, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv]
        · simp [huv, Ne.symm huv]; ring
        · intro k _ hk
          have hku : k ≠ u := fun h => hk (by simp [h])
          have hkv : k ≠ v := fun h => hk (by simp [h])
          simp [hku, hkv]
      · simp only [hju, hjv, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hw₀_supp j hju hjv, Ne.symm hju]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
    · subst j
      by_cases hiv : i = v
      · subst i; simp only [hiu, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv]
        · simp [Ne.symm huv]; ring
        · intro k _ hk
          have hku : k ≠ u := fun h => hk (by simp [h])
          have hkv : k ≠ v := fun h => hk (by simp [h])
          simp [hku, hkv]
      · simp only [hiu, hiv, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [hw₀_supp i hiu hiv]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
    · by_cases hiv : i = v <;> by_cases hjv : j = v
      · subst i; subst j; simp only [hiu, ↓reduceIte]
        rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv]
        · simp only [↓reduceIte, Ne.symm huv, star_neg, star_star]
          linear_combination hNorm2
        · intro k _ hk
          have hku : k ≠ u := fun h => hk (by simp [h])
          have hkv : k ≠ v := fun h => hk (by simp [h])
          simp [hku, hkv]
      · subst i; simp only [hiu, hju, hjv, ↓reduceIte]
        rw [Finset.sum_eq_single j]
        · simp [hju, hjv, Ne.symm hjv]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · subst j; simp only [hiu, hju, hiv, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · simp [hiu, hiv]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
      · simp only [hiu, hju, hiv, hjv, ↓reduceIte]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hk; simp [hk]
        · intro hm; exact (hm (Finset.mem_univ i)).elim
  exact ⟨hL, mul_eq_one_comm.mp hL⟩

/-- **Subbranch B2 — All `.siteA` Gates are Bus-Monomial in Basis `O`:**
Given a single-edge `H` (`{u, v}`) and a `.siteA` anchor `g₀` mapping inactive `a₀ ∉ {u, v}` to
`w₀ ⊗ W₀` with `supp(w₀) ⊆ {u, v}`, EVERY `.siteA` gate `g` (`localLiftA g ∈ ctx.G ∧ (localLiftA g)ᴴ ∈ ctx.G`)
satisfies `IsBusMonomialInBasis (singleEdgeBasisO u v w₀) (localLiftA g)` with unitary `2 × 2` blocks! -/
lemma siteA_isBusMonomialInBasis_O (ctx : QuantumContext B)
    (hFullA : HasFullAliceSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (g : SiteGate B) (hg : localLiftA g ∈ ctx.G) (hgH : (localLiftA g)ᴴ ∈ ctx.G) :
    ∃ (σ : Equiv.Perm (BusLabel B)) (U : BusLabel B → QMat),
      (∀ j, (U j)ᴴ * U j = 1 ∧ U j * (U j)ᴴ = 1) ∧
      ∀ (p q : Qubit) (r j : BusLabel B),
        (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * g * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀))
          (p, r) (q, j) = if r = σ j then U j p q else 0 := by
  let O := singleEdgeBasisO u v w₀
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
  have hInact_H0 : ∀ a : BusLabel B, a ≠ u → a ≠ v → ∀ b : BusLabel B, H a b = 0 := by
    intro a hau hav b; by_contra h0
    rcases hSE a b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hau rfl
    · exact hav rfl
  -- Helper: any `.siteA` gate `g'` (`localLiftA g' ∈ ctx.G ∧ (localLiftA g')ᴴ ∈ ctx.G`) on any inactive column `a ∉ {u, v}`
  -- satisfies `((1 ⊗ Oᴴ) * g') (p, r) (q, a) = if r = r_a then U_a p q else 0` for a unique row `r_a` and unitary `U_a`!
  have hInactCol : ∀ (g' : SiteGate B), localLiftA g' ∈ ctx.G → (localLiftA g')ᴴ ∈ ctx.G →
      ∀ a : BusLabel B, a ≠ u → a ≠ v →
      ∃ (r_a : BusLabel B) (U_a : QMat),
        (U_aᴴ * U_a = 1 ∧ U_a * U_aᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B),
          (((1 : QMat) ⊗ₖ Oᴴ) * g') (p, r) (q, a) = if r = r_a then U_a p q else 0 := by
    intro g' hg' hg'H a hau hav
    obtain ⟨vg, Wg, hvgU, hWgL, hg'_fac, hClique⟩ :=
      HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceA_inactive_product_and_clique ctx hFullA H hH hKern g' hg' hg'H a
        (hInact_H0 a hau hav)
    have hWgR : Wg * Wgᴴ = 1 := mul_eq_one_comm.mp hWgL
    -- Compute `((1 ⊗ Oᴴ) * g') (p, r) (q, a) = (Oᴴ *ᵥ vg) r * Wg p q`:
    let c_vec : BusLabel B → ℂ := fun r => ∑ s : BusLabel B, star (O s r) * vg s
    have hProdEntry : ∀ (p q : Qubit) (r : BusLabel B),
        (((1 : QMat) ⊗ₖ Oᴴ) * g') (p, r) (q, a) = c_vec r * Wg p q := fun p q r => by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul, hg'_fac, c_vec, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => by ring
      · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    have hc_unit : star c_vec ⬝ᵥ c_vec = 1 := by
      have h1 : ∑ r : BusLabel B, star (c_vec r) * c_vec r = ∑ s : BusLabel B, star (vg s) * vg s := by
        have hT : ∀ r : BusLabel B, star (c_vec r) * c_vec r =
            ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vg s₁) * vg s₂ * (O s₁ r * star (O s₂ r)) := fun r => by
          simp only [c_vec, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
        simp_rw [hT]
        rw [Finset.sum_comm]
        trans ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vg s₁) * vg s₂ *
            (∑ r : BusLabel B, O s₁ r * star (O s₂ r))
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => by rw [← Finset.mul_sum]
        · refine Finset.sum_congr rfl fun s₁ _ => ?_
          rw [Finset.sum_eq_single s₁]
          · have hO1 : ∑ r : BusLabel B, O s₁ r * star (O s₁ r) = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR s₁) s₁
            rw [hO1, mul_one]
          · intro s₂ _ hs2
            have hO0 : ∑ r : BusLabel B, O s₁ r * star (O s₂ r) = 0 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hs2] using congrFun (congrFun hOR s₁) s₂
            rw [hO0, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ s₁)).elim
      simpa [dotProduct, Pi.star_apply] using h1.trans hvgU
    -- Show `c_vec` has support of size `1`:
    have hSingle : ∃ r_a : BusLabel B, ∀ r : BusLabel B, r ≠ r_a → c_vec r = 0 := by
      by_cases hUV : vg u = 0 ∧ vg v = 0
      · -- `supp(vg) ⊆ M \ {u, v}` is an `H`-clique, hence a singleton `{r₀}`!
        obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, vg r ≠ 0 := by
          by_contra h; push_neg at h
          have h0 : star vg ⬝ᵥ vg = 0 := Finset.sum_eq_zero fun r _ => by simp [h r]
          rw [h0] at hvgU; exact zero_ne_one hvgU
        have hr₀u : r₀ ≠ u := fun h => hr₀ (h ▸ hUV.1)
        have hr₀v : r₀ ≠ v := fun h => hr₀ (h ▸ hUV.2)
        have hvg0 : ∀ s : BusLabel B, s ≠ r₀ → vg s = 0 := fun s hs => by
          rcases hClique s r₀ hs (by
            have hSym : H s r₀ = star (H r₀ s) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) r₀).symm
            rw [hSym, hInact_H0 r₀ hr₀u hr₀v s, star_zero]) with h1 | h2
          · exact h1
          · exact (hr₀ h2).elim
        refine ⟨r₀, fun r hr => ?_⟩
        simp only [c_vec]
        rw [Finset.sum_eq_single r₀]
        · simp only [O, singleEdgeBasisO]
          by_cases hru : r = u
          · subst hru; simp [hw₀_supp r₀ hr₀u hr₀v]
          · by_cases hrv : r = v
            · subst hrv; simp [hru, hr₀u, hr₀v]
            · simp [hru, hrv, Ne.symm hr]
        · intro s _ hs; simp [hvg0 s hs]
        · intro hm; exact (hm (Finset.mem_univ r₀)).elim
      · -- `supp(vg) ⊆ {u, v}`! So `c_vec r = 0` for all `r ∉ {u, v}`!
        have hvg_out : ∀ s : BusLabel B, s ≠ u → s ≠ v → vg s = 0 := fun s hsu hsv => by
          have hExUV : ∃ t : BusLabel B, (t = u ∨ t = v) ∧ vg t ≠ 0 := by
            by_cases hu : vg u ≠ 0
            · exact ⟨u, Or.inl rfl, hu⟩
            · push_neg at hu; exact ⟨v, Or.inr rfl, fun hv => hUV ⟨hu, hv⟩⟩
          obtain ⟨t, ht, hvt⟩ := hExUV
          have hst : s ≠ t := by rcases ht with rfl | rfl <;> assumption
          rcases hClique s t hst (hInact_H0 s hsu hsv t) with h1 | h2
          · exact h1
          · exact (hvt h2).elim
        have hc_out : ∀ r : BusLabel B, r ≠ u → r ≠ v → c_vec r = 0 := fun r hru hrv => by
          simp only [c_vec]
          refine Finset.sum_eq_zero fun s _ => ?_
          by_cases hs : s = u ∨ s = v
          · rcases hs with rfl | rfl <;> simp [O, singleEdgeBasisO, hru, hrv, Ne.symm hru, Ne.symm hrv]
          · push_neg at hs; simp [hvg_out s hs.1 hs.2]
        -- Apply `#225` to `g₀ᴴ * g'` at `a`: its `a₀`-th coordinate is `c_vec u * (W₀ᴴ * Wg)`!
        have hg0g' : localLiftA (g₀ᴴ * g') ∈ ctx.G := by
          have hEq : localLiftA (g₀ᴴ * g') = (localLiftA g₀)ᴴ * localLiftA g' := by
            rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
            ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
            simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.mul_apply,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            symm
            by_cases hb : b₁ = b₂
            · subst hb; simp only [↓reduceIte, one_mul]
              trans ∑ y : Qubit, ∑ x : Qubit, ∑ k : BusLabel B,
                  (if b₁ = y then (1 : ℂ) else 0) * g₀ᴴ (a₁, m₁) (x, k) *
                  ((if y = b₁ then (1 : ℂ) else 0) * g' (x, k) (a₂, m₂))
              · rw [Finset.sum_comm]
              · rw [Finset.sum_eq_single b₁]
                · simp [Fintype.sum_prod_type]
                · intro y _ hy; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hy]
                · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · simp only [hb, ↓reduceIte, zero_mul]
              refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
              by_cases h1 : b₁ = y
              · subst h1; simp [hb]
              · simp [h1]
          rw [hEq]; exact ctx.hG_mul _ hg₀H _ hg'
        have hg0g'H : (localLiftA (g₀ᴴ * g'))ᴴ ∈ ctx.G := ctx.hG_adj _ hg0g'
        obtain ⟨v', W', hv'U, hW'L, hg0g'_fac, hClique'⟩ :=
          HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceA_inactive_product_and_clique ctx hFullA H hH hKern (g₀ᴴ * g') hg0g' hg0g'H a
            (hInact_H0 a hau hav)
        have hW'R : W' * W'ᴴ = 1 := mul_eq_one_comm.mp hW'L
        -- Entry at `r = a₀` of `g₀ᴴ * g'` on column `a`:
        have hEntry_a0 : ∀ p q : Qubit, v' a₀ * W' p q = c_vec u * (W₀ᴴ * Wg) p q := fun p q => by
          rw [← hg0g'_fac p q a₀]
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), hg₀_col, hg'_fac, star_mul, c_vec,
            O, singleEdgeBasisO, ↓reduceIte]
          rw [Finset.sum_mul]
          trans ∑ s : BusLabel B, ∑ x : Qubit, (star (w₀ s) * vg s) * (star (W₀ x p) * Wg x q)
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun x _ => by ring
          · refine Finset.sum_congr rfl fun s _ => by rw [Finset.mul_sum]
        -- Compare norm² of both sides (`|v' a₀|² * 2 = |c_vec u|² * 2`), so `Complex.normSq (v' a₀) = Complex.normSq (c_vec u)`!
        have hNormEq : Complex.normSq (v' a₀) = Complex.normSq (c_vec u) := by
          have hSum : ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (v' a₀ * W' p q) =
              ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (c_vec u * (W₀ᴴ * Wg) p q) :=
            Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [hEntry_a0 p q]
          have hUnit2 : ∀ U : QMat, Uᴴ * U = 1 → ∑ p : Qubit, ∑ q : Qubit, Complex.normSq (U p q) = 2 := by
            intro U hUL
            have hCol : ∀ q : Qubit, ∑ p : Qubit, Complex.normSq (U p q) = 1 := fun q => by
              have h1 := congrFun (congrFun hUL q) q
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
              have hRe := congrArg Complex.re h1
              have hT : ∀ p, (star (U p q) * U p q).re = Complex.normSq (U p q) := fun p => by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
              simpa [Complex.re_sum, hT] using hRe
            rw [Finset.sum_comm]; simp_rw [hCol, Finset.sum_const, Finset.card_univ]; norm_num
          have hW0WgL : (W₀ᴴ * Wg)ᴴ * (W₀ᴴ * Wg) = 1 := by
            calc _ = Wgᴴ * (W₀ * W₀ᴴ) * Wg := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
              _ = 1 := by rw [hW₀R, Matrix.mul_one, hWgL]
          simp_rw [map_mul, ← Finset.mul_sum] at hSum
          rw [hUnit2 W' hW'L, hUnit2 (W₀ᴴ * Wg) hW0WgL] at hSum
          linarith
        by_cases hcu : c_vec u = 0
        · refine ⟨v, fun r hr => ?_⟩
          by_cases hru : r = u
          · subst hru; exact hcu
          · exact hc_out r hru hr
        · -- `v' a₀ ≠ 0` and `a₀` is inactive ⇒ `v' s = 0` for all `s ≠ a₀` ⇒ `|v' a₀|² = 1` ⇒ `|c_vec u|² = 1` ⇒ `c_vec v = 0`!
          have hv'a0 : v' a₀ ≠ 0 := by
            intro h0; rw [h0, map_zero] at hNormEq
            exact hcu (Complex.normSq_eq_zero.mp hNormEq.symm)
          have hv'0 : ∀ s : BusLabel B, s ≠ a₀ → v' s = 0 := fun s hs => by
            rcases hClique' s a₀ hs (by
              have hSym : H s a₀ = star (H a₀ s) := by
                simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) a₀).symm
              rw [hSym, hInact_H0 a₀ ha₀u ha₀v s, star_zero]) with h1 | h2
            · exact h1
            · exact (hv'a0 h2).elim
          have hv'1 : Complex.normSq (v' a₀) = 1 := by
            simp only [dotProduct, Pi.star_apply] at hv'U
            rw [Finset.sum_eq_single a₀] at hv'U
            · have hRe := congrArg Complex.re hv'U
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.one_re] at hRe
              exact hRe
            · intro s _ hs; simp [hv'0 s hs]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          have hcu1 : Complex.normSq (c_vec u) = 1 := hNormEq.symm.trans hv'1
          have hcv0 : c_vec v = 0 := by
            have hSumC : Complex.normSq (c_vec u) + Complex.normSq (c_vec v) = 1 := by
              simp only [dotProduct, Pi.star_apply] at hc_unit
              rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B))), Finset.sum_pair huv] at hc_unit
              · have hRe := congrArg Complex.re hc_unit
                have hN : ∀ z : ℂ, (star z * z).re = Complex.normSq z := fun z => by
                  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
                simpa [Complex.add_re, hN] using hRe
              · intro r _ hr
                have hru : r ≠ u := fun h => hr (by simp [h])
                have hrv : r ≠ v := fun h => hr (by simp [h])
                simp [hc_out r hru hrv]
            exact Complex.normSq_eq_zero.mp (by linarith)
          refine ⟨u, fun r hr => ?_⟩
          by_cases hrv : r = v
          · subst hrv; exact hcv0
          · exact hc_out r hr hrv
    obtain ⟨r_a, hr_a⟩ := hSingle
    have hcr1 : star (c_vec r_a) * c_vec r_a = 1 := by
      simp only [dotProduct, Pi.star_apply] at hc_unit
      rw [Finset.sum_eq_single r_a] at hc_unit
      · exact hc_unit
      · intro r _ hr; simp [hr_a r hr]
      · intro hm; exact (hm (Finset.mem_univ r_a)).elim
    refine ⟨r_a, c_vec r_a • Wg, ?_, ?_⟩
    · constructor
      · calc (c_vec r_a • Wg)ᴴ * (c_vec r_a • Wg) = (star (c_vec r_a) * c_vec r_a) • (Wgᴴ * Wg) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [hcr1, hWgL, one_smul]
      · calc (c_vec r_a • Wg) * (c_vec r_a • Wg)ᴴ = (c_vec r_a * star (c_vec r_a)) • (Wg * Wgᴴ) := by
              rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
          _ = 1 := by rw [mul_comm, hcr1, hWgR, one_smul]
    · intro p q r
      rw [hProdEntry p q r]
      by_cases hr : r = r_a
      · subst hr; simp [Matrix.smul_apply]
      · simp [hr, hr_a r hr]
  -- Now apply `hInactCol` to `g` on all `j ∉ {u, v}` AND to `g * g₀` on `a₀` (which gives column `u` of `G_O`)!
  let G_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g * ((1 : QMat) ⊗ₖ O)
  have hgU := localLiftA_unitary_pair ctx g hg
  have hG_OU : G_Oᴴ * G_O = 1 ∧ G_O * G_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc G_Oᴴ * G_O = ((1 : QMat) ⊗ₖ Oᴴ) * gᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * g * ((1 : QMat) ⊗ₖ O) := by
            simp [G_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (gᴴ * g) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hgU.1, Matrix.mul_one, hOL']
    · calc G_O * G_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * g * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * gᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [G_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (g * gᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hgU.2, Matrix.mul_one, hOL']
  have hColNotV : ∀ j : BusLabel B, j ≠ v →
      ∃ (r_j : BusLabel B) (U_j : QMat),
        (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B), G_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
    intro j hjv
    by_cases hju : j = u
    · subst j
      have hgg0 : localLiftA (g * g₀) ∈ ctx.G := by
        have hEq : localLiftA (g * g₀) = localLiftA g * localLiftA g₀ := by
          ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
          simp only [HeadlineShadowGQFTExclusion.localLiftA_apply, Matrix.mul_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          symm
          by_cases hb : b₁ = b₂
          · subst hb; simp only [↓reduceIte, one_mul]
            trans ∑ y : Qubit, ∑ x : Qubit, ∑ k : BusLabel B,
                (if b₁ = y then (1 : ℂ) else 0) * g (a₁, m₁) (x, k) *
                ((if y = b₁ then (1 : ℂ) else 0) * g₀ (x, k) (a₂, m₂))
            · rw [Finset.sum_comm]
            · rw [Finset.sum_eq_single b₁]
              · simp [Fintype.sum_prod_type]
              · intro y _ hy; refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun k _ => by simp [hy]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
          · simp only [hb, ↓reduceIte, zero_mul]
            refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
            by_cases h1 : b₁ = y
            · subst h1; simp [hb]
            · simp [h1]
        rw [hEq]; exact ctx.hG_mul _ hg _ hg₀
      obtain ⟨r_u, U_u, hUuU, hCol_a0⟩ := hInactCol (g * g₀) hgg0 (ctx.hG_adj _ hgg0) a₀ ha₀u ha₀v
      -- Compare `(((1 ⊗ Oᴴ) * (g * g₀)) (p, r) (q, a₀))` with `∑ a, G_O (p, r) (a, u) * W₀ a q`!
      have hRel : ∀ (p q : Qubit) (r : BusLabel B),
          ∑ a : Qubit, G_O (p, r) (a, u) * W₀ a q = if r = r_u then U_u p q else 0 := fun p q r => by
        rw [← hCol_a0 p q r]
        have hAssoc : ((1 : QMat) ⊗ₖ Oᴴ) * (g * g₀) = (((1 : QMat) ⊗ₖ Oᴴ) * g) * g₀ := by simp [Matrix.mul_assoc]
        rw [hAssoc]
        let M : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g
        change ∑ a : Qubit, (M * ((1 : QMat) ⊗ₖ O)) (p, r) (a, u) * W₀ a q = (M * g₀) (p, r) (q, a₀)
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hIn : (∑ x : Qubit, ∑ k : BusLabel B,
            M (p, r) (x, k) * ((if x = a then (1 : ℂ) else 0) * O k u)) =
            ∑ k : BusLabel B, M (p, r) (a, k) * w₀ k := by
          rw [Finset.sum_eq_single a]
          · simp [O, singleEdgeBasisO]
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ a)).elim
        rw [hIn, Finset.sum_mul]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [hg₀_col a q s]; ring
      refine ⟨r_u, U_u * W₀ᴴ, ?_, fun p q r => ?_⟩
      · constructor
        · calc (U_u * W₀ᴴ)ᴴ * (U_u * W₀ᴴ) = W₀ * (U_uᴴ * U_u) * W₀ᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hUuU.1, Matrix.mul_one, hW₀R]
        · calc (U_u * W₀ᴴ) * (U_u * W₀ᴴ)ᴴ = U_u * (W₀ᴴ * W₀) * U_uᴴ := by
                simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
            _ = 1 := by rw [hW₀L, Matrix.mul_one, hUuU.2]
      · have hSum : ∑ b : Qubit, (∑ a : Qubit, G_O (p, r) (a, u) * W₀ a b) * star (W₀ q b) =
            G_O (p, r) (q, u) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          rw [Finset.sum_eq_single q]
          · have h1 : ∑ b : Qubit, G_O (p, r) (q, u) * W₀ q b * star (W₀ q b) =
                G_O (p, r) (q, u) * ∑ b : Qubit, W₀ q b * star (W₀ q b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            have hW1 : ∑ b : Qubit, W₀ q b * star (W₀ q b) = 1 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₀R q) q
            rw [h1, hW1, mul_one]
          · intro a _ ha
            have h1 : ∑ b : Qubit, G_O (p, r) (a, u) * W₀ a b * star (W₀ q b) =
                G_O (p, r) (a, u) * ∑ b : Qubit, W₀ a b * star (W₀ q b) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
            have hW0 : ∑ b : Qubit, W₀ a b * star (W₀ q b) = 0 := by
              simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, ha] using congrFun (congrFun hW₀R a) q
            rw [h1, hW0, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [← hSum]
        simp_rw [hRel p _ r]
        by_cases hr : r = r_u
        · subst hr; simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        · simp [hr]
    · obtain ⟨r_j, U_j, hUjU, hGj⟩ := hInactCol g hg hgH j hju hjv
      refine ⟨r_j, U_j, hUjU, fun p q r => ?_⟩
      rw [← hGj p q r]
      simp only [G_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single j]
        · simp [O, singleEdgeBasisO, hju, hjv]
        · intro k _ hk; simp [O, singleEdgeBasisO, hju, hjv, hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
  -- Complete the last column `v` by finite unitary orthogonality!
  let S_col : Finset (BusLabel B) := Finset.univ.erase v
  let f : BusLabel B → BusLabel B := fun j => if hj : j ≠ v then Classical.choose (hColNotV j hj) else v
  have hf_inj : Set.InjOn f (S_col : Set (BusLabel B)) := by
    intro j₁ hj₁ j₂ hj₂ hEq
    by_contra hne12
    have h1v : j₁ ≠ v := (Finset.mem_erase.mp hj₁).1
    have h2v : j₂ ≠ v := (Finset.mem_erase.mp hj₂).1
    simp only [f, dif_pos h1v, dif_pos h2v] at hEq
    let U₁ := (Classical.choose_spec (hColNotV j₁ h1v)).choose
    let U₂ := (Classical.choose_spec (hColNotV j₂ h2v)).choose
    obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hColNotV j₁ h1v)).choose_spec
    obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hColNotV j₂ h2v)).choose_spec
    have hOrth : U₁ᴴ * U₂ = 0 := by
      ext p q
      have h0 := congrFun (congrFun hG_OU.1 (p, j₁)) (q, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        hne12, and_false, ↓reduceIte,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (Classical.choose (hColNotV j₁ h1v))]
      · rw [hG1 x p (Classical.choose (hColNotV j₁ h1v)), hG2 x q (Classical.choose (hColNotV j₁ h1v)),
          if_pos rfl, if_pos hEq]; rfl
      · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have h1 : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
      calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
    rw [hOrth, Matrix.zero_mul] at h1; exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hImgCard : (S_col.image f).card = Fintype.card (BusLabel B) - 1 := by
    rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]
  have hComplNonempty : (Finset.univ \ S_col.image f).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
    have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨v⟩
    omega
  obtain ⟨r_v, hr_v_mem⟩ := hComplNonempty
  have hr_v_not : r_v ∉ S_col.image f := (Finset.mem_sdiff.mp hr_v_mem).2
  have hr_v_unique : ∀ r : BusLabel B, r ∉ S_col.image f → r = r_v := by
    intro r hr
    have hCard1 : (Finset.univ \ S_col.image f).card = 1 := by
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
      have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨v⟩
      omega
    obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hCard1
    have h1 : r ∈ ({w} : Finset (BusLabel B)) := hw ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩
    have h2 : r_v ∈ ({w} : Finset (BusLabel B)) := hw ▸ hr_v_mem
    exact (Finset.mem_singleton.mp h1).trans (Finset.mem_singleton.mp h2).symm
  -- Every row `r ≠ r_v` is already filled by some `j ≠ v`, so `G_O (p, r) (q, v) = 0`!
  have hColV_zero : ∀ (p q : Qubit) (r : BusLabel B), r ≠ r_v → G_O (p, r) (q, v) = 0 := by
    intro p q r hrv
    have hr_in : r ∈ S_col.image f := by by_contra h; exact hrv (hr_v_unique r h)
    obtain ⟨j, hjS, hfj⟩ := Finset.mem_image.mp hr_in
    have hjv : j ≠ v := (Finset.mem_erase.mp hjS).1
    simp only [f, dif_pos hjv] at hfj
    let U_j := (Classical.choose_spec (hColNotV j hjv)).choose
    obtain ⟨hUjU, hGj⟩ := (Classical.choose_spec (hColNotV j hjv)).choose_spec
    have hSumJ : ∑ q' : Qubit, Complex.normSq (G_O (p, r) (q', j)) = 1 := by
      have h1 := congrFun (congrFun hUjU.2 p) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ q', (U_j p q' * star (U_j p q')).re = Complex.normSq (U_j p q') := fun q' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ q' : Qubit, Complex.normSq (U_j p q') = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun q' _ => by rw [hGj p q' r, if_pos hfj.symm]
    have hRow1 : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (G_O (p, r) (q', k)) = 1 := by
      have h1 := congrFun (congrFun hG_OU.2 (p, r)) (p, r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (q' : Qubit) (k : BusLabel B), (G_O (p, r) (q', k) * star (G_O (p, r) (q', k))).re =
          Complex.normSq (G_O (p, r) (q', k)) := fun q' k => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ q' : Qubit, ∑ k : BusLabel B,
        (if k = j then 0 else Complex.normSq (G_O (p, r) (q', k))) = 0 := by
      have hSplit : ∑ q' : Qubit, ∑ k : BusLabel B, Complex.normSq (G_O (p, r) (q', k)) =
          (∑ q' : Qubit, Complex.normSq (G_O (p, r) (q', j))) +
          (∑ q' : Qubit, ∑ k : BusLabel B, if k = j then 0 else Complex.normSq (G_O (p, r) (q', k))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun k hk => by simp [(Finset.mem_erase.mp hk).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Finset.sum_nonneg fun k _ => by
      by_cases hk : k = j <;> simp [hk, Complex.normSq_nonneg])).mp hRest0 q (Finset.mem_univ q)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => by
      by_cases hk : k = j <;> simp [hk, Complex.normSq_nonneg])).mp h0 v (Finset.mem_univ v)
    simp only [hjv.symm, ↓reduceIte] at h1
    exact Complex.normSq_eq_zero.mp h1
  let U_v : QMat := fun p q => G_O (p, r_v) (q, v)
  have hUvL : U_vᴴ * U_v = 1 := by
    ext p q
    have h1 := congrFun (congrFun hG_OU.1 (p, v)) (q, v)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
    rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single r_v]
    · rfl
    · intro r _ hr; simp [hColV_zero x p r hr]
    · intro hm; exact (hm (Finset.mem_univ r_v)).elim
  have hUvR : U_v * U_vᴴ = 1 := mul_eq_one_comm.mp hUvL
  let σ_fn : BusLabel B → BusLabel B := fun j => if j = v then r_v else f j
  have hσ_inj : Function.Injective σ_fn := by
    intro j₁ j₂ hEq
    by_cases h1 : j₁ = v <;> by_cases h2 : j₂ = v
    · exact h1.trans h2.symm
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact (hr_v_not (Finset.mem_image.mpr ⟨j₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩, hEq.symm⟩)).elim
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact (hr_v_not (Finset.mem_image.mpr ⟨j₁, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩, hEq⟩)).elim
    · simp only [σ_fn, h1, h2, ↓reduceIte] at hEq
      exact hf_inj (Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩) (Finset.mem_erase.mpr ⟨h2, Finset.mem_univ _⟩) hEq
  let σ : Equiv.Perm (BusLabel B) := Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
  let U : BusLabel B → QMat := fun j => if hj : j = v then U_v else (Classical.choose_spec (hColNotV j hj)).choose
  refine ⟨σ, U, ?_, ?_⟩
  · intro j
    by_cases hj : j = v
    · simp only [U, dif_pos hj]; exact ⟨hUvL, hUvR⟩
    · simp only [U, dif_neg hj]; exact (Classical.choose_spec (hColNotV j hj)).choose_spec.1
  · intro p q r j
    by_cases hj : j = v
    · subst hj
      have hσv : σ j = r_v := by simp [σ, σ_fn]
      simp only [hσv, U, dif_pos rfl]
      by_cases hr : r = r_v
      · subst hr; simp [U_v, G_O, O]
      · simp [hr]; exact hColV_zero p q r hr
    · have hσj : σ j = Classical.choose (hColNotV j hj) := by simp [σ, σ_fn, f, hj]
      simp only [hσj, U, dif_neg hj]
      exact (Classical.choose_spec (hColNotV j hj)).choose_spec.2 p q r

/-- **Helper B2.4a (`siteB_ann_AB_eq_zero`):**
From `ctx.hAnn.1` on `(localLiftB h)ᴴ * localLiftA g₀` and the rank-1 kernel element
`X₀₁ = |a₀⟩⟨O c₁| ∈ K_H`, full Bob slice span forces `∑ k, (A_k)ᴴ * X * B_k = 0` for all `X : QMat`,
where `A_k p q = ∑ r, star (O r u) * h (p, r) (q, k)` and `B_k p q = ∑ r, star (O r v) * h (p, r) (q, k)`. -/
private lemma siteB_ann_AB_eq_zero (ctx : QuantumContext B)
    (hFullB : HasFullBobSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (h : SiteGate B) (hhH : (localLiftB h)ᴴ ∈ ctx.G) :
    let O := singleEdgeBasisO u v w₀
    let A : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
    let B_op : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
    ∀ X : QMat, ∑ k : BusLabel B, (A k)ᴴ * X * B_op k = 0 := by
  intro O A B_op X
  have _ := hH
  have _ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
  have hW₁R : W₁ * W₁ᴴ = 1 := mul_eq_one_comm.mp hW₁L
  have hInact_a0 : ∀ b : BusLabel B, H b a₀ = 0 := fun b => by
    by_contra h0
    rcases hSE b a₀ h0 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact ha₀v h1
    · exact ha₀u h1
  -- Build `X₀₁ = |a₀⟩⟨O c₁| ∈ InQuantumShadowKernel`:
  let X₀₁ : BusMat B := fun i j => if i = a₀ then star (O j c₁) else 0
  have hX₀₁_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀₁ := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = a₀
      · subst i
        have hOa0 : O a₀ c₁ = 0 := by
          simp only [O, singleEdgeBasisO]
          by_cases hcu : c₁ = u
          · subst hcu; simp [hw₀_supp a₀ ha₀u ha₀v]
          · by_cases hcv : c₁ = v
            · subst hcv; simp [hcu, ha₀u, ha₀v]
            · simp [hcu, hcv, hc₁a₀.symm]
        simp [X₀₁, hOa0]
      · simp [X₀₁, hi]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_eq_single a₀]
      · simp [hInact_a0 i]
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
  -- Apply `ctx.hAnn.1` to `U := (localLiftB h)ᴴ * localLiftA g₀`:
  let U : Gate B := (localLiftB h)ᴴ * localLiftA g₀
  have hU_mem : U ∈ ctx.G := ctx.hG_mul _ hhH _ hg₀
  have hAnn : partialTraceRight (U * (ctx.ω.matrix ⊗ₖ X₀₁) * Uᴴ) = 0 :=
    (ctx.hAnn U hU_mem X₀₁ hX₀₁_ker).1
  -- Compute `(U * (1 ⊗ E_{a₀, a₀}))` on column `a₀` and `(U * (1 ⊗ |O c₁⟩))`!
  have hU_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (k : BusLabel B),
      U ((a₁, b₁), k) ((a₂, b₂), a₀) = W₀ a₁ a₂ * (A k)ᴴ b₁ b₂ := fun a₁ b₁ a₂ b₂ k => by
    simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
      HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, hg₀_col, A, O, singleEdgeBasisO, star_sum, star_mul,
          star_star, one_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      · intro y _ hy; refine Finset.sum_eq_zero fun r _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  have hU_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (k : BusLabel B),
      (∑ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁) = W₁ a₁ a₂ * (B_op k)ᴴ b₁ b₂ := by
    intro a₁ b₁ a₂ b₂ k
    have h1 : (∑ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁) =
        ∑ r : BusLabel B, star (h (b₂, r) (b₁, k)) * (g₀ * ((1 : QMat) ⊗ₖ O)) (a₁, r) (a₂, c₁) := by
      have hT : ∀ l : BusLabel B, U ((a₁, b₁), k) ((a₂, b₂), l) * O l c₁ =
          ∑ r : BusLabel B, star (h (b₂, r) (b₁, k)) * (g₀ (a₁, r) (a₂, l) * O l c₁) := fun l => by
        simp only [U, Matrix.mul_apply, Matrix.conjTranspose_apply,
          HeadlineShadowGQFTExclusion.localLiftB_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun r _ => by ring
          · intro y _ hy; exact Finset.sum_eq_zero (fun r _ => by simp [hy])
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        · intro x _ hx
          exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx])
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hT]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [← Finset.mul_sum]; congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [h1]
    dsimp only [O]
    simp_rw [hg₀_c1]
    simp only [B_op, Matrix.conjTranspose_apply, star_sum, star_mul, star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Therefore `0 = (W₀ᴴ ⊗ 1) * partialTraceRight(U (ω ⊗ X₀₁) Uᴴ) * (W₁ ⊗ 1)` gives `∀ a₁ a₂, ∑ k, (A k)ᴴ * siteBSlice ω a₁ a₂ * B_op k = 0`!
  have hSlice0 : ∀ a₁ a₂ : Qubit, ∑ k : BusLabel B, (A k)ᴴ * siteBSlice ctx.ω.matrix a₁ a₂ * B_op k = 0 := by
    intro a₁ a₂
    have hConj0 : (W₀ᴴ ⊗ₖ (1 : QMat)) * partialTraceRight (U * (ctx.ω.matrix ⊗ₖ X₀₁) * Uᴴ) * (W₁ ⊗ₖ (1 : QMat)) = 0 := by
      rw [hAnn, Matrix.mul_zero, Matrix.zero_mul]
    have hPTR : partialTraceRight (U * (ctx.ω.matrix ⊗ₖ X₀₁) * Uᴴ) =
        ∑ k : BusLabel B, (W₀ ⊗ₖ (A k)ᴴ) * ctx.ω.matrix * (W₁ᴴ ⊗ₖ B_op k) := by
      ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
      simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.kroneckerMap_apply, X₀₁,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
            U ((p₁, q₁), k) ((x₁, x₂), m) * (ctx.ω.matrix (x₁, x₂) (y₁, y₂) * (if m = a₀ then star (O l c₁) else 0))) =
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) * star (O l c₁) := by
        intro y₁ y₂ l
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₂ _ => ?_
        rw [Finset.sum_eq_single a₀]
        · simp [mul_assoc]
        · intro m _ hm; simp [hm]
        · intro hm; exact (hm (Finset.mem_univ a₀)).elim
      simp_rw [hS1]
      trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, U ((p₁, q₁), k) ((x₁, x₂), a₀) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) *
          star (∑ l : BusLabel B, U ((p₂, q₂), k) ((y₁, y₂), l) * O l c₁)
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · simp_rw [hU_a0, hU_c1, star_mul]
        refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [Matrix.conjTranspose_apply, star_star]
        simp_rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
    rw [hPTR, Matrix.mul_sum, Matrix.sum_mul] at hConj0
    have hTerm : ∀ k : BusLabel B,
        (W₀ᴴ ⊗ₖ (1 : QMat)) * ((W₀ ⊗ₖ (A k)ᴴ) * ctx.ω.matrix * (W₁ᴴ ⊗ₖ B_op k)) * (W₁ ⊗ₖ (1 : QMat)) =
        ((1 : QMat) ⊗ₖ (A k)ᴴ) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ B_op k) := fun k => by
      calc _ = ((W₀ᴴ ⊗ₖ (1 : QMat)) * (W₀ ⊗ₖ (A k)ᴴ)) * ctx.ω.matrix * ((W₁ᴴ ⊗ₖ B_op k) * (W₁ ⊗ₖ (1 : QMat))) := by
            simp [Matrix.mul_assoc]
        _ = _ := by
            rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hW₀L, hW₁L, Matrix.one_mul, Matrix.mul_one]
    simp_rw [hTerm] at hConj0
    ext b₁ b₂
    have hE := congrFun (congrFun hConj0 (a₁, b₁)) (a₂, b₂)
    simp only [Matrix.sum_apply, Matrix.zero_apply] at hE ⊢
    rw [← hE]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, siteBSlice,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    symm
    rw [Finset.sum_eq_single a₂]
    · refine Finset.sum_congr rfl fun y _ => ?_
      simp only [↓reduceIte, one_mul]; congr 1
      rw [Finset.sum_eq_single a₁]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun z _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    · intro y _ hy; refine Finset.sum_eq_zero fun z _ => by simp [hy]
    · intro hm; exact (hm (Finset.mem_univ a₂)).elim
  obtain ⟨c, hc⟩ := hFullB X
  rw [hc]
  have hLin : ∑ k : BusLabel B, (A k)ᴴ * (∑ p : Qubit × Qubit, c p • siteBSlice ctx.ω.matrix p.1 p.2) * B_op k =
      ∑ p : Qubit × Qubit, c p • (∑ k : BusLabel B, (A k)ᴴ * siteBSlice ctx.ω.matrix p.1 p.2 * B_op k) := by
    simp_rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
    rw [Finset.sum_comm]
  rw [hLin]
  refine Finset.sum_eq_zero fun p _ => by rw [hSlice0 p.1 p.2, smul_zero]

/-- **Helper B2.4b (`siteB_inact_col_mono_O`):**
For EVERY `.siteB` gate `h` (`localLiftB h ∈ ctx.G ∧ (localLiftB h)ᴴ ∈ ctx.G`) and EVERY inactive
`j ∉ {u, v}`, column `j` of `((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)` is supported on a SINGLE
row `r_j` with a unitary `2 × 2` block! -/
private lemma siteB_inact_col_mono_O (ctx : QuantumContext B)
    (hFullB : HasFullBobSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G)
    (j : BusLabel B) (hju : j ≠ u) (hjv : j ≠ v) :
    let O := singleEdgeBasisO u v w₀
    ∃ (r_j : BusLabel B) (U_j : QMat),
      (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
      ∀ (p q : Qubit) (r : BusLabel B),
        (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) =
          if r = r_j then U_j p q else 0 := by
  intro O
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hInact_H0 : ∀ a : BusLabel B, a ≠ u → a ≠ v → ∀ b : BusLabel B, H a b = 0 := by
    intro a hau hav b; by_contra h0
    rcases hSE a b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact hau rfl
    · exact hav rfl
  obtain ⟨vj, Wj, hvjU, hWjL, hh_fac, hClique⟩ :=
    HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceB_inactive_product_and_clique ctx hFullB H hH hKern h hh hhH j
      (hInact_H0 j hju hjv)
  have hWjR : Wj * Wjᴴ = 1 := mul_eq_one_comm.mp hWjL
  let c_vec : BusLabel B → ℂ := fun r => ∑ s : BusLabel B, star (O s r) * vj s
  have hProdEntry : ∀ (p q : Qubit) (r : BusLabel B),
      (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) = c_vec r * Wj p q := fun p q r => by
    have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)) (p, r) (q, j) =
        (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, r) (q, j) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single q]
      · rw [Finset.sum_eq_single j]
        · simp [O, singleEdgeBasisO, hju, hjv]
        · intro k _ hk; simp [O, singleEdgeBasisO, hju, hjv, hk]
        · intro hm; exact (hm (Finset.mem_univ j)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ q)).elim
    rw [h1]
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    rw [Finset.sum_eq_single p]
    · simp only [↓reduceIte, one_mul, hh_fac, c_vec, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ p)).elim
  have hc_unit : star c_vec ⬝ᵥ c_vec = 1 := by
    have h1 : ∑ r : BusLabel B, star (c_vec r) * c_vec r = ∑ s : BusLabel B, star (vj s) * vj s := by
      have hT : ∀ r : BusLabel B, star (c_vec r) * c_vec r =
          ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vj s₁) * vj s₂ * (O s₁ r * star (O s₂ r)) := fun r => by
        simp only [c_vec, star_sum, star_mul, star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s₁ _ => Finset.sum_congr rfl fun s₂ _ => by ring
      simp_rw [hT]; rw [Finset.sum_comm]
      trans ∑ s₁ : BusLabel B, ∑ s₂ : BusLabel B, star (vj s₁) * vj s₂ *
          (∑ r : BusLabel B, O s₁ r * star (O s₂ r))
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => by rw [← Finset.mul_sum]
      · refine Finset.sum_congr rfl fun s₁ _ => ?_
        rw [Finset.sum_eq_single s₁]
        · have hO1 : ∑ r : BusLabel B, O s₁ r * star (O s₁ r) = 1 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hOR s₁) s₁
          rw [hO1, mul_one]
        · intro s₂ _ hs2
          have hO0 : ∑ r : BusLabel B, O s₁ r * star (O s₂ r) = 0 := by
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Ne.symm hs2] using congrFun (congrFun hOR s₁) s₂
          rw [hO0, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ s₁)).elim
    simpa [dotProduct, Pi.star_apply] using h1.trans hvjU
  -- Show `c_vec` has support of size `1`:
  have hSingle : ∃ r_j : BusLabel B, ∀ r : BusLabel B, r ≠ r_j → c_vec r = 0 := by
    by_cases hUV : vj u = 0 ∧ vj v = 0
    · obtain ⟨r₀, hr₀⟩ : ∃ r : BusLabel B, vj r ≠ 0 := by
        by_contra h0; push_neg at h0
        have hS : star vj ⬝ᵥ vj = 0 := Finset.sum_eq_zero fun r _ => by simp [h0 r]
        rw [hS] at hvjU; exact zero_ne_one hvjU
      have hr₀u : r₀ ≠ u := fun h0 => hr₀ (h0 ▸ hUV.1)
      have hr₀v : r₀ ≠ v := fun h0 => hr₀ (h0 ▸ hUV.2)
      have hvj0 : ∀ s : BusLabel B, s ≠ r₀ → vj s = 0 := fun s hs => by
        rcases hClique s r₀ hs (by
          have hSym : H s r₀ = star (H r₀ s) := by
            simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq s) r₀).symm
          rw [hSym, hInact_H0 r₀ hr₀u hr₀v s, star_zero]) with h1 | h2
        · exact h1
        · exact (hr₀ h2).elim
      refine ⟨r₀, fun r hr => ?_⟩
      simp only [c_vec]
      rw [Finset.sum_eq_single r₀]
      · simp only [O, singleEdgeBasisO]
        by_cases hru : r = u
        · subst hru; simp [hw₀_supp r₀ hr₀u hr₀v]
        · by_cases hrv : r = v
          · subst hrv; simp [hru, hr₀u, hr₀v]
          · simp [hru, hrv, Ne.symm hr]
      · intro s _ hs; simp [hvj0 s hs]
      · intro hm; exact (hm (Finset.mem_univ r₀)).elim
    · have hvj_out : ∀ s : BusLabel B, s ≠ u → s ≠ v → vj s = 0 := fun s hsu hsv => by
        have hExUV : ∃ t : BusLabel B, (t = u ∨ t = v) ∧ vj t ≠ 0 := by
          by_cases hu : vj u ≠ 0
          · exact ⟨u, Or.inl rfl, hu⟩
          · push_neg at hu; exact ⟨v, Or.inr rfl, fun hv => hUV ⟨hu, hv⟩⟩
        obtain ⟨t, ht, hvt⟩ := hExUV
        have hst : s ≠ t := by rcases ht with rfl | rfl <;> assumption
        rcases hClique s t hst (hInact_H0 s hsu hsv t) with h1 | h2
        · exact h1
        · exact (hvt h2).elim
      have hc_out : ∀ r : BusLabel B, r ≠ u → r ≠ v → c_vec r = 0 := fun r hru hrv => by
        simp only [c_vec]
        refine Finset.sum_eq_zero fun s _ => ?_
        by_cases hs : s = u ∨ s = v
        · rcases hs with rfl | rfl <;> simp [O, singleEdgeBasisO, hru, hrv, Ne.symm hru, Ne.symm hrv]
        · push_neg at hs; simp [hvj_out s hs.1 hs.2]
      -- Prove `c_vec u = 0 ∨ c_vec v = 0` via the 3-line `marginalB` contraction!
      let A : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
      let B_op : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
      have hAB0 := siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
        g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h hhH
      have hAj : A j = c_vec u • Wj := by
        ext p q; simp only [A, c_vec, Matrix.smul_apply, smul_eq_mul, hh_fac, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      have hBj : B_op j = c_vec v • Wj := by
        ext p q; simp only [B_op, c_vec, Matrix.smul_apply, smul_eq_mul, hh_fac, Finset.sum_mul]
        refine Finset.sum_congr rfl fun r _ => by ring
      -- Let `ρB p q := ∑ a, ctx.ω.matrix (a, p) (a, q)` (Bob marginal, `Tr(ρB) = 1`):
      let ρB : QMat := fun p q => ∑ a : Qubit, ctx.ω.matrix (a, p) (a, q)
      have hTrρB : ρB.trace = 1 := by
        have h1 := ctx.ω.trace_one
        simp only [Matrix.trace, Matrix.diag_apply, ρB, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] at h1 ⊢
        rw [Finset.sum_comm]; exact h1
      -- From `M_{a₀} := compressedEffect ctx.ω.matrix ((localLiftA g₀)ᴴ * localLiftB h) a₀ ∈ InSH H`:
      -- for EVERY `k ≠ j`, `M_{a₀} k j = 0`, which equals `c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace`!
      have hM_kj0 : ∀ k : BusLabel B, k ≠ j → c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace = 0 := by
        intro k hkj
        let V : Gate B := (localLiftA g₀)ᴴ * localLiftB h
        have hV : V ∈ ctx.G := ctx.hG_mul _ hg₀H _ hh
        have hInSH : InSH H (compressedEffect ctx.ω.matrix V a₀) := by
          rw [inSH_iff_trace_zero_ker H hH hd hne]
          intro X hXd hHX
          exact (ctx.hAnn V hV X ((hKern X).mpr ⟨hXd, hHX⟩)).2 a₀
        obtain ⟨d, γ, hDec⟩ := hInSH
        have hM0 : compressedEffect ctx.ω.matrix V a₀ k j = 0 := by
          have h1 := congrFun (congrFun hDec k) j
          have hHkj : H k j = 0 := by
            have hSym : H k j = star (H j k) := by
              simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq k) j).symm
            rw [hSym, hInact_H0 j hju hjv k, star_zero]
          simp [hkj, hHkj] at h1
          exact h1
        -- Compute `V ((a, b), a₀) ((a', b'), l) = W₀ᴴ a a' * A l b b'`!
        have hV_a0 : ∀ (a b a' b' : Qubit) (l : BusLabel B),
            V ((a, b), a₀) ((a', b'), l) = W₀ᴴ a a' * A l b b' := fun a b a' b' l => by
          simp only [V, Matrix.mul_apply, Matrix.conjTranspose_apply,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          rw [Finset.sum_eq_single a']
          · rw [Finset.sum_eq_single b]
            · simp only [↓reduceIte, hg₀_col, star_mul, one_mul, A, O, singleEdgeBasisO, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r _ => by ring
            · intro y _ hy; refine Finset.sum_eq_zero fun r _ => by simp [hy]
            · intro hm; exact (hm (Finset.mem_univ b)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun r _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ a')).elim
        -- Compute `compressedEffect ctx.ω.matrix V a₀ k j = (ρB * (A k)ᴴ * A j).trace`:
        have hMeq : compressedEffect ctx.ω.matrix V a₀ k j = c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace := by
          have hInner : ∀ p q : Path,
              (Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * V) (q, k) (p, j) =
              ∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, k)) * V ((a, b), a₀) (p, j) := by
            intro p q
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
              Matrix.one_apply, Matrix.single, Matrix.of_apply, Prod.mk.injEq,
              Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_eq_single a₀]
            · congr 1
              rw [Finset.sum_eq_single a]
              · rw [Finset.sum_eq_single b]
                · rw [Finset.sum_eq_single a₀]
                  · simp
                  · intro l _ hl; simp [Ne.symm hl]
                  · intro hm; exact (hm (Finset.mem_univ a₀)).elim
                · intro x₂ _ hx2; refine Finset.sum_eq_zero fun l _ => by simp [hx2]
                · intro hm; exact (hm (Finset.mem_univ b)).elim
              · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun l _ => by simp [hx1]
              · intro hm; exact (hm (Finset.mem_univ a)).elim
            · intro m _ hm
              rw [Finset.sum_eq_zero (fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun l _ => by simp [Ne.symm hm]),
                zero_mul]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          simp only [compressedEffect, hInner, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          simp_rw [hV_a0, hAj, Matrix.smul_apply, smul_eq_mul, star_mul]
          have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
          have hW0_sum : ∀ p₁ q₁ : Qubit, ∑ a : Qubit, star (W₀ᴴ a q₁) * W₀ᴴ a p₁ = if q₁ = p₁ then 1 else 0 := fun p₁ q₁ => by
            have h1 := congrFun (congrFun (by simpa [Matrix.conjTranspose_conjTranspose] using hW₀R) q₁) p₁
            simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
          calc ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
                  ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                    ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
              = c_vec u * ∑ p₂ : Qubit, ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                  ctx.ω.matrix (p₁, p₂) (q₁, q₂) * (∑ a : Qubit, star (W₀ᴴ a q₁) * W₀ᴴ a p₁) *
                  (∑ b : Qubit, star (A k b q₂) * Wj b p₂) := by
                    rw [Finset.mul_sum]
                    trans ∑ p₂ : Qubit, ∑ q₂ : Qubit, ∑ p₁ : Qubit, ∑ q₁ : Qubit,
                        ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                          ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
                    · rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun p₂ _ => ?_
                      trans ∑ p₁ : Qubit, ∑ q₂ : Qubit, ∑ q₁ : Qubit,
                          ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                            ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂))
                      · refine Finset.sum_congr rfl fun p₁ _ => Finset.sum_comm
                      · rw [Finset.sum_comm]
                    · refine Finset.sum_congr rfl fun p₂ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p₁ _ => ?_
                      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₁ _ => ?_
                      have hStep : ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
                          ∑ a : Qubit, ∑ b : Qubit, (star (A k b q₂) * star (W₀ᴴ a q₁)) * (W₀ᴴ a p₁ * (c_vec u * Wj b p₂)) =
                          c_vec u * (ctx.ω.matrix (p₁, p₂) (q₁, q₂) * (∑ a : Qubit, star (W₀ᴴ a q₁) * W₀ᴴ a p₁) *
                          (∑ b : Qubit, star (A k b q₂) * Wj b p₂)) := by
                        generalize c_vec u = cu
                        trans ∑ a : Qubit, ∑ b : Qubit,
                            cu * (ctx.ω.matrix (p₁, p₂) (q₁, q₂) * (star (W₀ᴴ a q₁) * W₀ᴴ a p₁) * (star (A k b q₂) * Wj b p₂))
                        · rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun a _ => ?_
                          rw [Finset.mul_sum]
                          refine Finset.sum_congr rfl fun b _ => by ring
                        · symm
                          rw [Finset.mul_sum (a := ctx.ω.matrix (p₁, p₂) (q₁, q₂)), Finset.sum_mul, Finset.mul_sum]
                          refine Finset.sum_congr rfl fun a _ => ?_
                          rw [Finset.mul_sum, Finset.mul_sum]
                      exact hStep
            _ = c_vec u * ∑ p₂ : Qubit, ∑ q₂ : Qubit, ρB p₂ q₂ * (∑ b : Qubit, star (A k b q₂) * Wj b p₂) := by
                    congr 1; refine Finset.sum_congr rfl fun p₂ _ => Finset.sum_congr rfl fun q₂ _ => ?_
                    simp_rw [hW0_sum, ← Finset.sum_mul]; congr 1
                    simp only [ρB]; refine Finset.sum_congr rfl fun p₁ _ => ?_
                    rw [Finset.sum_eq_single p₁]
                    · simp
                    · intro q₁ _ hq1; simp [hq1]
                    · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            _ = c_vec u * (ρB * (Wjᴴ * A k)ᴴ).trace := by
                    congr 1
                    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_mul,
                      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_apply, Finset.mul_sum]
        rw [← hMeq]; exact hM0
      -- Now execute the 3-line `ρB` contraction to deduce `c_vec u = 0 ∨ c_vec v = 0`!
      by_cases hcu : c_vec u = 0
      · refine ⟨v, fun r hr => ?_⟩
        by_cases hru : r = u
        · subst hru; exact hcu
        · exact hc_out r hru hr
      · have hTr0 : ∀ k : BusLabel B, k ≠ j → (ρB * (Wjᴴ * A k)ᴴ).trace = 0 := fun k hkj =>
          (mul_eq_zero.mp (hM_kj0 k hkj)).resolve_left hcu
        -- Define `S k := Wjᴴ * A k` and `T k := Wjᴴ * B_op k`. From `hAB0`, `∀ X, ∑ k, (S k)ᴴ * X * T k = 0`!
        let S : BusLabel B → QMat := fun k => Wjᴴ * A k
        let T : BusLabel B → QMat := fun k => Wjᴴ * B_op k
        have hST0 : ∀ X : QMat, ∑ k : BusLabel B, (S k)ᴴ * X * T k = 0 := fun X => by
          have h1 := hAB0 (Wj * X * Wjᴴ)
          have hEq : ∑ k : BusLabel B, (S k)ᴴ * X * T k =
              ∑ k : BusLabel B, (A k)ᴴ * (Wj * X * Wjᴴ) * B_op k :=
            Finset.sum_congr rfl fun k _ => by simp [S, T, Matrix.conjTranspose_mul, Matrix.mul_assoc]
          rw [hEq, h1]
        -- Contract `X = E_{p, 0}` at entry `(r, 0)` with `ρB p r`!
        have hProd0 : star (c_vec u) * c_vec v = 0 := by
          let Ep0 : Qubit → QMat := fun p => Matrix.of fun a b => if a = p ∧ b = 0 then (1 : ℂ) else 0
          have hSum0 : ∑ p : Qubit, ∑ r : Qubit, ρB p r *
              (∑ k : BusLabel B, (S k)ᴴ * Ep0 p * T k) r 0 = 0 :=
            Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun r _ => by rw [hST0]; simp
          have hEval : ∀ (p r : Qubit) (k : BusLabel B),
              ((S k)ᴴ * Ep0 p * T k) r 0 =
              (S k)ᴴ r p * T k 0 0 := fun p r k => by
            simp only [Ep0, Matrix.mul_apply, Matrix.of_apply]
            rw [Finset.sum_eq_single 0]
            · congr 1
              rw [Finset.sum_eq_single p]
              · simp
              · intro a _ ha; simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p)).elim
            · intro b _ hb
              rw [Finset.sum_eq_zero (fun a _ => by simp [hb]), zero_mul]
            · intro hm; exact (hm (Finset.mem_univ 0)).elim
          have hSwap : ∑ p : Qubit, ∑ r : Qubit, ρB p r *
              (∑ k : BusLabel B, (S k)ᴴ * Ep0 p * T k) r 0 =
              ∑ k : BusLabel B, (ρB * (S k)ᴴ).trace * T k 0 0 := by
            simp_rw [Matrix.sum_apply, hEval, Finset.mul_sum]
            trans ∑ k : BusLabel B, ∑ p : Qubit, ∑ r : Qubit, ρB p r * ((S k)ᴴ r p * T k 0 0)
            · trans ∑ p : Qubit, ∑ k : BusLabel B, ∑ r : Qubit, ρB p r * ((S k)ᴴ r p * T k 0 0)
              · refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
              · rw [Finset.sum_comm]
            · refine Finset.sum_congr rfl fun k _ => ?_
              simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Finset.sum_mul]
              refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ => by ring
          rw [hSwap] at hSum0
          rw [Finset.sum_eq_single j] at hSum0
          · have hSj : S j = c_vec u • (1 : QMat) := by
              simp [S, hAj, hWjL]
            have hTj : T j = c_vec v • (1 : QMat) := by
              simp [T, hBj, hWjL]
            rw [hSj, hTj, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.mul_one,
              Matrix.trace_smul, hTrρB] at hSum0
            simpa using hSum0
          · intro k _ hk; rw [hTr0 k hk, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ j)).elim
        have hcv : c_vec v = 0 := (mul_eq_zero.mp hProd0).resolve_left (star_ne_zero.mpr hcu)
        refine ⟨u, fun r hr => ?_⟩
        by_cases hrv : r = v
        · subst hrv; exact hcv
        · exact hc_out r hr hrv
  obtain ⟨r_j, hr_j⟩ := hSingle
  have hcr1 : star (c_vec r_j) * c_vec r_j = 1 := by
    simp only [dotProduct, Pi.star_apply] at hc_unit
    rw [Finset.sum_eq_single r_j] at hc_unit
    · exact hc_unit
    · intro r _ hr; simp [hr_j r hr]
    · intro hm; exact (hm (Finset.mem_univ r_j)).elim
  refine ⟨r_j, c_vec r_j • Wj, ?_, ?_⟩
  · constructor
    · calc (c_vec r_j • Wj)ᴴ * (c_vec r_j • Wj) = (star (c_vec r_j) * c_vec r_j) • (Wjᴴ * Wj) := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [hcr1, hWjL, one_smul]
    · calc (c_vec r_j • Wj) * (c_vec r_j • Wj)ᴴ = (c_vec r_j * star (c_vec r_j)) • (Wj * Wjᴴ) := by
            rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        _ = 1 := by rw [mul_comm, hcr1, hWjR, one_smul]
  · intro p q r
    rw [hProdEntry p q r]
    by_cases hr : r = r_j
    · subst hr; simp [Matrix.smul_apply]
    · simp [hr, hr_j r hr]

/-- **Helper B2.4c (`siteB_blockUV_mono_O`):**
If `H_O := ((1 ⊗ Oᴴ) * h * (1 ⊗ O))` preserves `{u, v} ⊕ (M \ {u, v})`, then its `2 × 2` block on
`{u, v}` is strictly monomial (`Ã₀ = 0 ∨ Ã₁ = 0`). -/
private lemma siteB_blockUV_mono_O (ctx : QuantumContext B)
    (hFullA : HasFullAliceSliceSpan ctx.ω.matrix) (hFullB : HasFullBobSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (_hd : ∀ i, H i i = 0) (_hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G)
    (hPresUV : ∀ (p q : Qubit) (r j : BusLabel B),
      ((r = u ∨ r = v) ∧ j ≠ u ∧ j ≠ v ∨ (j = u ∨ j = v) ∧ r ≠ u ∧ r ≠ v) →
      (((1 : QMat) ⊗ₖ (singleEdgeBasisO u v w₀)ᴴ) * h * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, j) = 0) :
    let O := singleEdgeBasisO u v w₀
    let H_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)
    (fun p q => H_O (p, u) (q, u)) = (0 : QMat) ∨ (fun p q => H_O (p, u) (q, v)) = (0 : QMat) := by
  intro O H_O
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  have hW₀R : W₀ * W₀ᴴ = 1 := mul_eq_one_comm.mp hW₀L
  have hW₁R : W₁ * W₁ᴴ = 1 := mul_eq_one_comm.mp hW₁L
  let A₀ : QMat := fun p q => H_O (p, u) (q, u)
  let A₁ : QMat := fun p q => H_O (p, u) (q, v)
  let B₀ : QMat := fun p q => H_O (p, v) (q, u)
  let B₁ : QMat := fun p q => H_O (p, v) (q, v)
  by_contra hNot
  push_neg at hNot
  obtain ⟨hA₀_ne, hA₁_ne⟩ := hNot
  -- Unitarity of `H_O` on `{u, v}`:
  have hhU : hᴴ * h = 1 ∧ h * hᴴ = 1 := by
    have h1 := ctx.hG_unit _ hh
    have hEq1 : localLiftB (hᴴ * h) = (localLiftB h)ᴴ * localLiftB h := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single a₁]
        · simp [Fintype.sum_prod_type]
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : a₁ = x
        · subst h1; simp [ha]
        · simp [h1]
    have hL : hᴴ * h = 1 := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      have h0 := congrFun (congrFun (hEq1.trans h1.1) ((0, b₁), m₁)) ((0, b₂), m₂)
      simpa [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply] using h0
    exact ⟨hL, mul_eq_one_comm.mp hL⟩
  have hH_OU : H_Oᴴ * H_O = 1 ∧ H_O * H_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc H_Oᴴ * H_O = ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * h * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (hᴴ * h) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.1, Matrix.mul_one, hOL']
    · calc H_O * H_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * h * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * hᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (h * hᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.2, Matrix.mul_one, hOL']
  have hBlockU_R : A₀ * A₀ᴴ + A₁ * A₁ᴴ = 1 ∧ A₀ * B₀ᴴ + A₁ * B₁ᴴ = 0 := by
    constructor
    · ext p q
      have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A₀, A₁, Matrix.one_apply]
      rw [← Finset.sum_add_distrib, ← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro k _ hk
        have hku : k ≠ u := fun h0 => hk (by simp [h0])
        have hkv : k ≠ v := fun h0 => hk (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV p x u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)]
    · ext p q
      have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, v)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, huv, and_false,
        ↓reduceIte, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, A₀, A₁, B₀, B₁, Matrix.zero_apply]
      rw [← Finset.sum_add_distrib, ← h1]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro k _ hk
        have hku : k ≠ u := fun h0 => hk (by simp [h0])
        have hkv : k ≠ v := fun h0 => hk (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV p x u k (Or.inl ⟨Or.inl rfl, hku, hkv⟩)]
  -- Step 1: From `siteB_ann_AB_eq_zero` on `h` AND on `hᴴ`, we get:
  -- (i) `∀ X : QMat, A₀ᴴ * X * B₀ + A₁ᴴ * X * B₁ = 0`, AND
  -- (ii) `∀ Y : QMat, A₀ * Y * A₁ᴴ + B₀ * Y * B₁ᴴ = 0`!
  have hRel1 : ∀ X : QMat, A₀ᴴ * X * B₀ + A₁ᴴ * X * B₁ = 0 := by
    intro X
    have h0 := siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h hhH X
    let Ak : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * h (p, r) (q, k)
    let Bk : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * h (p, r) (q, k)
    have hChg : ∑ k : BusLabel B, (Ak k)ᴴ * X * Bk k =
        A₀ᴴ * X * B₀ + A₁ᴴ * X * B₁ := by
      have hA_exp : ∀ (k : BusLabel B) (p q : Qubit),
          Ak k p q =
          A₀ p q * star (O k u) + A₁ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, u) (q, k) =
            (H_O * ((1 : QMat) ⊗ₖ Oᴴ)) (p, u) (q, k) := by
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * h = H_O * ((1 : QMat) ⊗ₖ Oᴴ) := by
            have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
            simp [H_O, Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, u) (q, k) = Ak k p q := by
          simp only [Ak, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV p q u j (Or.inl ⟨Or.inl rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hB_exp : ∀ (k : BusLabel B) (p q : Qubit),
          Bk k p q =
          B₀ p q * star (O k u) + B₁ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, v) (q, k) =
            (H_O * ((1 : QMat) ⊗ₖ Oᴴ)) (p, v) (q, k) := by
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * h = H_O * ((1 : QMat) ⊗ₖ Oᴴ) := by
            have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
            simp [H_O, Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * h) (p, v) (q, k) = Bk k p q := by
          simp only [Bk, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV p q v j (Or.inl ⟨Or.inr rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hMatA : ∀ k : BusLabel B,
          Ak k =
          star (O k u) • A₀ + star (O k v) • A₁ := fun k => by
        ext p q; rw [hA_exp k p q]; simp [mul_comm]
      have hMatB : ∀ k : BusLabel B,
          Bk k =
          star (O k u) • B₀ + star (O k v) • B₁ := fun k => by
        ext p q; rw [hB_exp k p q]; simp [mul_comm]
      simp_rw [hMatA, hMatB]
      have hT : ∀ k : BusLabel B,
          (star (O k u) • A₀ + star (O k v) • A₁)ᴴ * X * (star (O k u) • B₀ + star (O k v) • B₁) =
          (O k u * star (O k u)) • (A₀ᴴ * X * B₀) + (O k u * star (O k v)) • (A₀ᴴ * X * B₁) +
          (O k v * star (O k u)) • (A₁ᴴ * X * B₀) + (O k v * star (O k v)) • (A₁ᴴ * X * B₁) := fun k => by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star, Matrix.add_mul, Matrix.mul_add,
          Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        rw [mul_comm (star (O k u)) (O k u), mul_comm (star (O k u)) (O k v),
          mul_comm (star (O k v)) (O k u), mul_comm (star (O k v)) (O k v)]
        abel
      simp_rw [hT, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hOuu : ∑ k : BusLabel B, O k u * star (O k u) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL u) u
      have hOvv : ∑ k : BusLabel B, O k v * star (O k v) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL v) v
      have hOuv : ∑ k : BusLabel B, O k u * star (O k v) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Ne.symm huv] using congrFun (congrFun hOL v) u
      have hOvu : ∑ k : BusLabel B, O k v * star (O k u) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, huv] using congrFun (congrFun hOL u) v
      rw [hOuu, hOvv, hOuv, hOvu]; simp
    rw [← hChg]; exact h0
  have hRel2 : ∀ Y : QMat, A₀ * Y * A₁ᴴ + B₀ * Y * B₁ᴴ = 0 := by
    intro Y
    -- Apply `siteB_ann_AB_eq_zero` to `hᴴ` (since `(localLiftB hᴴ)ᴴ = localLiftB h ∈ ctx.G`)!
    have hhH_adj : (localLiftB hᴴ)ᴴ ∈ ctx.G := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hh
    have h0 := siteB_ann_AB_eq_zero ctx hFullB H hH hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hᴴ hhH_adj Y
    let Ak' : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r u) * hᴴ (p, r) (q, k)
    let Bk' : BusLabel B → QMat := fun k p q => ∑ r : BusLabel B, star (O r v) * hᴴ (p, r) (q, k)
    have hChg : ∑ k : BusLabel B, (Ak' k)ᴴ * Y * Bk' k =
        A₀ * Y * A₁ᴴ + B₀ * Y * B₁ᴴ := by
      have hH_OH : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * ((1 : QMat) ⊗ₖ O) = H_Oᴴ := by
        simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
      have hA_exp : ∀ (k : BusLabel B) (p q : Qubit),
          Ak' k p q =
          A₀ᴴ p q * star (O k u) + B₀ᴴ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, u) (q, k) = (H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ)) (p, u) (q, k) := by
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ = H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ) := by
            have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
            rw [← hH_OH]; simp [Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, u) (q, k) = Ak' k p q := by
          simp only [Ak', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV q p j u (Or.inr ⟨Or.inl rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hB_exp : ∀ (k : BusLabel B) (p q : Qubit),
          Bk' k p q =
          A₁ᴴ p q * star (O k u) + B₁ᴴ p q * star (O k v) := fun k p q => by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, v) (q, k) = (H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ)) (p, v) (q, k) := by
          have hE : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ = H_Oᴴ * ((1 : QMat) ⊗ₖ Oᴴ) := by
            have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
              rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
            rw [← hH_OH]; simp [Matrix.mul_assoc, hOR']
          rw [hE]
        have hL : (((1 : QMat) ⊗ₖ Oᴴ) * hᴴ) (p, v) (q, k) = Bk' k p q := by
          simp only [Bk', Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single p]
          · simp
          · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
          · intro hm; exact (hm (Finset.mem_univ p)).elim
        rw [← hL, h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single q]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro j _ hj
            have hju : j ≠ u := fun h0 => hj (by simp [h0])
            have hjv : j ≠ v := fun h0 => hj (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV q p j v (Or.inr ⟨Or.inr rfl, hju, hjv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun j _ => by simp [hx]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      have hMatA : ∀ k : BusLabel B,
          Ak' k =
          star (O k u) • A₀ᴴ + star (O k v) • B₀ᴴ := fun k => by
        ext p q; rw [hA_exp k p q]; simp [mul_comm]
      have hMatB : ∀ k : BusLabel B,
          Bk' k =
          star (O k u) • A₁ᴴ + star (O k v) • B₁ᴴ := fun k => by
        ext p q; rw [hB_exp k p q]; simp [mul_comm]
      simp_rw [hMatA, hMatB]
      have hT : ∀ k : BusLabel B,
          (star (O k u) • A₀ᴴ + star (O k v) • B₀ᴴ)ᴴ * Y * (star (O k u) • A₁ᴴ + star (O k v) • B₁ᴴ) =
          (O k u * star (O k u)) • (A₀ * Y * A₁ᴴ) + (O k u * star (O k v)) • (A₀ * Y * B₁ᴴ) +
          (O k v * star (O k u)) • (B₀ * Y * A₁ᴴ) + (O k v * star (O k v)) • (B₀ * Y * B₁ᴴ) := fun k => by
        simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, star_star, Matrix.conjTranspose_conjTranspose,
          Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
        rw [mul_comm (star (O k u)) (O k u), mul_comm (star (O k u)) (O k v),
          mul_comm (star (O k v)) (O k u), mul_comm (star (O k v)) (O k v)]
        abel
      simp_rw [hT, Finset.sum_add_distrib, ← Finset.sum_smul]
      have hOuu : ∑ k : BusLabel B, O k u * star (O k u) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL u) u
      have hOvv : ∑ k : BusLabel B, O k v * star (O k v) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL v) v
      have hOuv : ∑ k : BusLabel B, O k u * star (O k v) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, Ne.symm huv] using congrFun (congrFun hOL v) u
      have hOvu : ∑ k : BusLabel B, O k v * star (O k u) = 0 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm, huv] using congrFun (congrFun hOL u) v
      rw [hOuu, hOvv, hOuv, hOvu]; simp
    rw [← hChg]; exact h0
  -- Step 2: Solve `hRel2` (`A₀ Y A₁ᴴ + B₀ Y B₁ᴴ = 0`) + `hBlockU_R` + `hRel1`:
  -- `∃ (U₀ : QMat) (v₀₀ v₀₁ v₁₀ v₁₁ : ℂ), U₀ᴴ * U₀ = 1 ∧ U₀ * U₀ᴴ = 1 ∧ A₀ = v₀₀ • U₀ ∧ A₁ = v₀₁ • U₀ ∧ B₀ = v₁₀ • U₀ ∧ B₁ = v₁₁ • U₀ ∧ v₀₀ * star v₀₁ ≠ 0 ∧ v₁₀ * star v₁₁ = -(v₀₀ * star v₀₁)`!
  obtain ⟨p₀, q₀, hA0pq⟩ : ∃ p q : Qubit, A₀ p q ≠ 0 := by
    by_contra h0; push_neg at h0; exact hA₀_ne (by ext p q; exact h0 p q)
  obtain ⟨r₀, s₀, hA1rs⟩ : ∃ r s : Qubit, A₁ r s ≠ 0 := by
    by_contra h0; push_neg at h0; exact hA₁_ne (by ext r s; exact h0 r s)
  have hE_rel : ∀ p q r s : Qubit, A₀ p q * star (A₁ r s) + B₀ p q * star (B₁ r s) = 0 := by
    intro p q r s
    have h1 := congrFun (congrFun (hRel2 (Matrix.of fun a b => if a = q ∧ b = s then (1 : ℂ) else 0)) p) r
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.zero_apply] at h1
    have hS : ∀ M N : QMat, (∑ x : Qubit, (∑ y : Qubit, M p y * (if y = q ∧ x = s then (1 : ℂ) else 0)) * star (N r x)) =
        M p q * star (N r s) := fun M N => by
      rw [Finset.sum_eq_single s]
      · congr 1
        rw [Finset.sum_eq_single q]
        · simp
        · intro y _ hy; simp [hy]
        · intro hm; exact (hm (Finset.mem_univ q)).elim
      · intro x _ hx; rw [Finset.sum_eq_zero (fun y _ => by simp [hx]), zero_mul]
      · intro hm; exact (hm (Finset.mem_univ s)).elim
    rw [hS A₀ A₁, hS B₀ B₁] at h1; exact h1
  have hB0pq_ne : B₀ p₀ q₀ ≠ 0 := by
    intro h0; have h1 := hE_rel p₀ q₀ r₀ s₀; rw [h0, zero_mul, add_zero] at h1
    exact mul_ne_zero hA0pq (star_ne_zero.mpr hA1rs) h1
  have hB1rs_ne : B₁ r₀ s₀ ≠ 0 := by
    intro h0; have h1 := hE_rel p₀ q₀ r₀ s₀; rw [h0, star_zero, mul_zero, add_zero] at h1
    exact mul_ne_zero hA0pq (star_ne_zero.mpr hA1rs) h1
  let c : ℂ := B₀ p₀ q₀ / A₀ p₀ q₀
  have hc_ne : c ≠ 0 := div_ne_zero hB0pq_ne hA0pq
  have hB0_eq : B₀ = c • A₀ := by
    ext p q
    have h1 := hE_rel p q r₀ s₀
    have h2 := hE_rel p₀ q₀ r₀ s₀
    have hMul : (B₀ p q * A₀ p₀ q₀ - B₀ p₀ q₀ * A₀ p q) * star (B₁ r₀ s₀) = 0 := by
      linear_combination A₀ p₀ q₀ * h1 - A₀ p q * h2
    have hEq := sub_eq_zero.mp ((mul_eq_zero.mp hMul).resolve_right (star_ne_zero.mpr hB1rs_ne))
    simp only [Matrix.smul_apply, smul_eq_mul, c]
    rw [div_mul_eq_mul_div, eq_div_iff hA0pq]; exact hEq
  have hB1_eq : B₁ = (-(1 / star c)) • A₁ := by
    ext r s
    have h1 := hE_rel p₀ q₀ r s
    have hB0_val : B₀ p₀ q₀ = c * A₀ p₀ q₀ := by simp [c, div_mul_cancel₀ _ hA0pq]
    rw [hB0_val] at h1
    have hMul : A₀ p₀ q₀ * (star (A₁ r s) + c * star (B₁ r s)) = 0 := by linear_combination h1
    have hS0 := (mul_eq_zero.mp hMul).resolve_left hA0pq
    have hConj := congrArg star hS0
    simp only [star_add, star_mul, star_star, star_zero] at hConj
    simp only [Matrix.smul_apply, smul_eq_mul, neg_mul, one_div]
    rw [← neg_eq_iff_add_eq_zero] at hConj
    have h2 : star c * B₁ r s = -A₁ r s := by linear_combination -hConj
    calc B₁ r s = (star c)⁻¹ * (star c * B₁ r s) := by rw [inv_mul_cancel_left₀ (star_ne_zero.mpr hc_ne)]
      _ = -((star c)⁻¹ * A₁ r s) := by rw [h2, mul_neg]
  -- Plug `hB0_eq, hB1_eq` into `hBlockU_R`:
  have hc2_pos : 0 < 1 + Complex.normSq c := by linarith [Complex.normSq_nonneg c]
  have hA0_unit_sc : A₀ * A₀ᴴ = (((1 / (1 + Complex.normSq c) : ℝ) : ℂ)) • (1 : QMat) := by
    have h1 := hBlockU_R.1
    have h2 := hBlockU_R.2
    rw [hB0_eq, hB1_eq, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.mul_smul] at h2
    have hSc : star (-(1 / star c)) = -(1 / c) := by simp
    rw [hSc] at h2
    have hA1sq : A₁ * A₁ᴴ = ((Complex.normSq c : ℝ) : ℂ) • (A₀ * A₀ᴴ) := by
      have hns : c * star c = ((Complex.normSq c : ℝ) : ℂ) := by rw [Complex.star_def, Complex.mul_conj]
      have h3 := congrArg (c • ·) h2
      dsimp only at h3
      simp only [smul_add, smul_neg, smul_smul, smul_zero, mul_one_div_cancel hc_ne, neg_smul, one_smul] at h3
      rw [hns] at h3
      exact (eq_of_sub_eq_zero (by rw [← h3, sub_eq_add_neg])).symm
    rw [hA1sq] at h1
    have h4 : ((1 + Complex.normSq c : ℝ) : ℂ) • (A₀ * A₀ᴴ) = 1 := by
      rw [Complex.ofReal_add, Complex.ofReal_one, add_smul, one_smul]; exact h1
    have hInv : (1 / (1 + Complex.normSq c)) * (1 + Complex.normSq c) = 1 := one_div_mul_cancel hc2_pos.ne'
    have h5 := congrArg ((((1 / (1 + Complex.normSq c) : ℝ) : ℂ)) • ·) h4
    dsimp only at h5
    rw [smul_smul, ← Complex.ofReal_mul, hInv, Complex.ofReal_one, one_smul] at h5
    exact h5
  have hA1_unit_sc : A₁ * A₁ᴴ = (((Complex.normSq c / (1 + Complex.normSq c) : ℝ) : ℂ)) • (1 : QMat) := by
    have h1 := hBlockU_R.1
    rw [hA0_unit_sc] at h1
    have h2 : A₁ * A₁ᴴ = 1 - ((1 / (1 + Complex.normSq c) : ℝ) : ℂ) • (1 : QMat) := eq_sub_of_add_eq' h1
    rw [h2]
    have hEqR : (1 : ℝ) - 1 / (1 + Complex.normSq c) = Complex.normSq c / (1 + Complex.normSq c) := by
      field_simp [hc2_pos.ne']; ring
    rw [← hEqR, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
  -- Define unitary `U₀ := r₀⁻¹ • A₀` and `U₁ := r₁⁻¹ • A₁`:
  let r0 : ℝ := Real.sqrt (1 / (1 + Complex.normSq c))
  let r1 : ℝ := Real.sqrt (Complex.normSq c / (1 + Complex.normSq c))
  have hr0_pos : 0 < r0 := Real.sqrt_pos.mpr (div_pos one_pos hc2_pos)
  have hr1_pos : 0 < r1 := Real.sqrt_pos.mpr (div_pos (Complex.normSq_pos.mpr hc_ne) hc2_pos)
  have hr0_sq : r0 * r0 = 1 / (1 + Complex.normSq c) := Real.mul_self_sqrt (div_pos one_pos hc2_pos).le
  have hr1_sq : r1 * r1 = Complex.normSq c / (1 + Complex.normSq c) :=
    Real.mul_self_sqrt (div_pos (Complex.normSq_pos.mpr hc_ne) hc2_pos).le
  let U₀ : QMat := (((r0⁻¹ : ℝ) : ℂ)) • A₀
  let U₁ : QMat := (((r1⁻¹ : ℝ) : ℂ)) • A₁
  have hU0R : U₀ * U₀ᴴ = 1 := by
    simp only [U₀, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hA0_unit_sc, ← Complex.ofReal_mul]
    have h1 : r0⁻¹ * (r0⁻¹ * (1 / (1 + Complex.normSq c))) = 1 := by
      rw [← hr0_sq]; field_simp [hr0_pos.ne']
    rw [h1, Complex.ofReal_one, one_smul]
  have hU0L : U₀ᴴ * U₀ = 1 := mul_eq_one_comm.mp hU0R
  have hU1R : U₁ * U₁ᴴ = 1 := by
    simp only [U₁, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, hA1_unit_sc, ← Complex.ofReal_mul]
    have h1 : r1⁻¹ * (r1⁻¹ * (Complex.normSq c / (1 + Complex.normSq c))) = 1 := by
      rw [← hr1_sq]; field_simp [hr1_pos.ne']
    rw [h1, Complex.ofReal_one, one_smul]
  have hU1L : U₁ᴴ * U₁ = 1 := mul_eq_one_comm.mp hU1R
  have hA0_eq : A₀ = ((r0 : ℝ) : ℂ) • U₀ := by
    simp only [U₀, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr0_pos.ne', Complex.ofReal_one, one_smul]
  have hA1_eq : A₁ = ((r1 : ℝ) : ℂ) • U₁ := by
    simp only [U₁, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hr1_pos.ne', Complex.ofReal_one, one_smul]
  -- Step 3: From `hRel1` (`∀ X, A₀ᴴ X B₀ + A₁ᴴ X B₁ = 0`), deduce `∀ X, U₀ᴴ X U₀ = U₁ᴴ X U₁`, hence `U₁ = e • U₀`!
  have hU01_conj : ∀ X : QMat, U₀ᴴ * X * U₀ = U₁ᴴ * X * U₁ := by
    intro X
    have h1 := hRel1 X
    rw [hB0_eq, hB1_eq, hA0_eq, hA1_eq] at h1
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal] at h1
    have hCoeffEq : -(1 / (starRingEnd ℂ) c) * ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ) =
        -(c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by
      have hns : c * (starRingEnd ℂ) c = ((Complex.normSq c : ℝ) : ℂ) := Complex.mul_conj c
      have hr : ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ) = ((Complex.normSq c : ℝ) : ℂ) * (((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_mul, hr1_sq, hr0_sq]; ring
      have hsc_ne : (starRingEnd ℂ) c ≠ 0 := (map_ne_zero _).mpr hc_ne
      calc -(1 / (starRingEnd ℂ) c) * ((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ)
          = -((1 / (starRingEnd ℂ) c) * (((r1 : ℝ) : ℂ) * ((r1 : ℝ) : ℂ))) := by ring
        _ = -((1 / (starRingEnd ℂ) c) * ((c * (starRingEnd ℂ) c) * (((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)))) := by rw [hr, ← hns]
        _ = -(((1 / (starRingEnd ℂ) c) * (starRingEnd ℂ) c) * (c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ))) := by ring
        _ = -(c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ)) := by rw [one_div_mul_cancel hsc_ne, one_mul]
    rw [hCoeffEq, neg_smul, ← sub_eq_add_neg, ← smul_sub] at h1
    have hCoeffNe : c * ((r0 : ℝ) : ℂ) * ((r0 : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc_ne (by exact_mod_cast hr0_pos.ne')) (by exact_mod_cast hr0_pos.ne')
    exact sub_eq_zero.mp ((smul_eq_zero.mp h1).resolve_left hCoeffNe)
  let e_mat : QMat := U₁ * U₀ᴴ
  have he_comm : ∀ X : QMat, e_mat * X = X * e_mat := fun X => by
    have h1 := hU01_conj X
    calc e_mat * X = U₁ * (U₀ᴴ * X * U₀) * U₀ᴴ := by simp [e_mat, Matrix.mul_assoc, hU0R]
      _ = U₁ * (U₁ᴴ * X * U₁) * U₀ᴴ := by rw [h1]
      _ = (U₁ * U₁ᴴ) * X * (U₁ * U₀ᴴ) := by simp [Matrix.mul_assoc]
      _ = X * e_mat := by rw [hU1R, Matrix.one_mul]
  let e : ℂ := e_mat 0 0
  have he_sc : e_mat = e • (1 : QMat) := by
    have h01 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 0) 1
    have h11 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 0 ∧ j = 1 then 1 else 0)) 1) 1
    have h00 := congrFun (congrFun (he_comm (Matrix.of fun i j => if i = 1 ∧ j = 0 then 1 else 0)) 0) 0
    simp only [Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two] at h01 h11 h00
    simp at h01 h11 h00
    ext i j; fin_cases i <;> fin_cases j <;> simp [e, h01, h11, h00]
  have hU1_eq : U₁ = e • U₀ := by
    calc U₁ = (U₁ * U₀ᴴ) * U₀ := by rw [Matrix.mul_assoc, hU0L, Matrix.mul_one]
      _ = e • U₀ := by change e_mat * U₀ = _; rw [he_sc, Matrix.smul_mul, Matrix.one_mul]
  have he_ne : e ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hU1_eq
    rw [hU1_eq, Matrix.zero_mul] at hU1R; exact zero_ne_one (congrFun (congrFun hU1R 0) 0)
  -- Express `A₀, A₁, B₀, B₁` all as scalar multiples of `U₀`!
  let v00 : ℂ := ((r0 : ℝ) : ℂ)
  let v01 : ℂ := ((r1 : ℝ) : ℂ) * e
  let v10 : ℂ := c * ((r0 : ℝ) : ℂ)
  let v11 : ℂ := -(1 / star c) * ((r1 : ℝ) : ℂ) * e
  have hA0_v : A₀ = v00 • U₀ := hA0_eq
  have hA1_v : A₁ = v01 • U₀ := by rw [hA1_eq, hU1_eq, smul_smul]
  have hB0_v : B₀ = v10 • U₀ := by rw [hB0_eq, hA0_eq, smul_smul]
  have hB1_v : B₁ = v11 • U₀ := by rw [hB1_eq, hA1_eq, hU1_eq, smul_smul, smul_smul]
  have hv_prod_ne : v00 * star v01 ≠ 0 := by
    dsimp only [v00, v01]
    exact mul_ne_zero (by exact_mod_cast hr0_pos.ne') (star_ne_zero.mpr (mul_ne_zero (by exact_mod_cast hr1_pos.ne') he_ne))
  have hv_opp : v10 * star v11 = -(v00 * star v01) := by
    simp only [v00, v01, v10, v11, star_mul, star_neg, star_div₀, star_one,
      Complex.star_def, Complex.conj_ofReal, Complex.conj_conj]
    calc c * ((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * (((r1 : ℝ) : ℂ) * -(1 / c)))
        = -((c * (1 / c)) * (((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * ((r1 : ℝ) : ℂ)))) := by ring
      _ = -(((r0 : ℝ) : ℂ) * ((starRingEnd ℂ) e * ((r1 : ℝ) : ℂ))) := by rw [mul_one_div_cancel hc_ne, one_mul]
  -- Step 4: Now use `V := (localLiftA g₀)ᴴ * localLiftB h * localLiftA g₀ ∈ ctx.G` on `X₀₁ = |a₀⟩⟨O c₁| ∈ K_H`!
  have hInact_a0 : ∀ b : BusLabel B, H b a₀ = 0 := fun b => by
    by_contra h0; rcases hSE b a₀ h0 with ⟨_, h1⟩ | ⟨_, h1⟩
    · exact ha₀v h1
    · exact ha₀u h1
  let X₀₁ : BusMat B := fun i j => if i = a₀ then star (O j c₁) else 0
  have hX₀₁_ker : InQuantumShadowKernel ctx.ω.matrix ctx.T X₀₁ := by
    rw [hKern]
    refine ⟨fun i => ?_, ?_⟩
    · by_cases hi : i = a₀
      · subst i
        have hOa0 : O a₀ c₁ = 0 := by
          simp only [O, singleEdgeBasisO]
          by_cases hcu : c₁ = u
          · subst hcu; simp [hw₀_supp a₀ ha₀u ha₀v]
          · by_cases hcv : c₁ = v
            · subst hcv; simp [hcu, ha₀u, ha₀v]
            · simp [hcu, hcv, hc₁a₀.symm]
        simp [X₀₁, hOa0]
      · simp [X₀₁, hi]
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_eq_single a₀]
      · simp [hInact_a0 i]
      · intro k _ hk; simp [hk]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
  let V : Gate B := (localLiftA g₀)ᴴ * localLiftB h * localLiftA g₀
  have hV_mem : V ∈ ctx.G := ctx.hG_mul _ (ctx.hG_mul _ hg₀H _ hh) _ hg₀
  have hV_ann1 : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ X₀₁) * Vᴴ) = 0 :=
    (ctx.hAnn V hV_mem X₀₁ hX₀₁_ker).1
  have hV_ann2 : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = 0 :=
    (ctx.hAnn V hV_mem X₀₁ hX₀₁_ker).2 a₀
  -- Compute `(localLiftB h * localLiftA g₀)` on `a₀` and on `O c₁`!
  have hhg₀_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (s : BusLabel B),
      (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), a₀) =
      W₀ a₁ a₂ * (O s u * A₀ b₁ b₂ + O s v * B₀ b₁ b₂) := fun a₁ b₁ a₂ b₂ s => by
    simp only [Matrix.mul_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
      HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    rw [Finset.sum_eq_single a₁]
    · rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul, hg₀_col]
        have h1 : (∑ k : BusLabel B, h (b₁, s) (b₂, k) * (w₀ k * W₀ a₁ a₂)) =
            W₀ a₁ a₂ * (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, u) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
          rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, O, singleEdgeBasisO]
            refine Finset.sum_congr rfl fun k _ => by ring
          · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        have h2 : (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, u) =
            (((1 : QMat) ⊗ₖ O) * H_O) (b₁, s) (b₂, u) := by
          have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
            rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
          have hE : h * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * H_O := by
            simp [H_O, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ O) ((1 : QMat) ⊗ₖ Oᴴ), hOR']
          rw [hE]
        rw [h1, h2]
        congr 1
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single b₁]
        · simp only [↓reduceIte, one_mul]
          rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
          · rw [Finset.sum_pair huv]
          · intro r _ hr
            have hru : r ≠ u := fun h0 => hr (by simp [h0])
            have hrv : r ≠ v := fun h0 => hr (by simp [h0])
            dsimp only [H_O, O]; simp [hPresUV b₁ b₂ r u (Or.inr ⟨Or.inl rfl, hru, hrv⟩)]
        · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      · intro y _ hy; refine Finset.sum_eq_zero fun k _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ a₁)).elim
  have hhg₀_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (s : BusLabel B),
      (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁) =
      W₁ a₁ a₂ * (O s u * A₁ b₁ b₂ + O s v * B₁ b₁ b₂) := fun a₁ b₁ a₂ b₂ s => by
    have h1 : (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁) =
        ∑ k : BusLabel B, h (b₁, s) (b₂, k) * (g₀ * ((1 : QMat) ⊗ₖ O)) (a₁, k) (a₂, c₁) := by
      have hT : ∀ l : BusLabel B, (localLiftB h * localLiftA g₀) ((a₁, b₁), s) ((a₂, b₂), l) * O l c₁ =
          ∑ k : BusLabel B, h (b₁, s) (b₂, k) * (g₀ (a₁, k) (a₂, l) * O l c₁) := fun l => by
        simp only [Matrix.mul_apply, HeadlineShadowGQFTExclusion.localLiftB_apply,
          HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₂]
          · simp only [↓reduceIte, one_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun k _ => by ring
          · intro y _ hy; exact Finset.sum_eq_zero (fun k _ => by simp [hy])
          · intro hm; exact (hm (Finset.mem_univ b₂)).elim
        · intro x _ hx
          exact Finset.sum_eq_zero (fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx])
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hT]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum]; congr 1
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single a₂]
      · simp
      · intro x _ hx; refine Finset.sum_eq_zero fun l _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [h1]
    dsimp only [O]
    simp_rw [hg₀_c1]
    have h2 : (∑ k : BusLabel B, h (b₁, s) (b₂, k) * (O k v * W₁ a₁ a₂)) =
        W₁ a₁ a₂ * (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, v) := by
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B), Finset.mul_sum]
      rw [Finset.sum_eq_single b₂]
      · simp only [↓reduceIte, one_mul]
        refine Finset.sum_congr rfl fun k _ => by ring
      · intro x _ hx; exact Finset.sum_eq_zero fun k _ => by simp [hx]
      · intro hm; exact (hm (Finset.mem_univ b₂)).elim
    have h3 : (h * ((1 : QMat) ⊗ₖ O)) (b₁, s) (b₂, v) = (((1 : QMat) ⊗ₖ O) * H_O) (b₁, s) (b₂, v) := by
      have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
      have hE : h * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * H_O := by
        simp [H_O, Matrix.mul_assoc, ← Matrix.mul_assoc ((1 : QMat) ⊗ₖ O) ((1 : QMat) ⊗ₖ Oᴴ), hOR']
      rw [hE]
    rw [h2, h3]; congr 1
    simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
    rw [Finset.sum_eq_single b₁]
    · simp only [↓reduceIte, one_mul]
      rw [← Finset.sum_subset (Finset.subset_univ ({u, v} : Finset (BusLabel B)))]
      · rw [Finset.sum_pair huv]
      · intro r _ hr
        have hru : r ≠ u := fun h0 => hr (by simp [h0])
        have hrv : r ≠ v := fun h0 => hr (by simp [h0])
        dsimp only [H_O, O]; simp [hPresUV b₁ b₂ r v (Or.inr ⟨Or.inr rfl, hru, hrv⟩)]
    · intro x _ hx; refine Finset.sum_eq_zero fun r _ => by simp [Ne.symm hx]
    · intro hm; exact (hm (Finset.mem_univ b₁)).elim
  -- Now apply `(localLiftA g₀)ᴴ`!
  -- Remember `g₀ᴴ (a₁, r) (x, u_O) = δ_{r, a₀} * W₀ᴴ a₁ x`, AND `g₀ᴴ (a₁, r) (x, v_O) = O r c₁ * W₁ᴴ a₁ x`!
  have hg₀U := localLiftA_unitary_pair ctx g₀ hg₀
  have hg₀H_u : ∀ (a₁ x : Qubit) (r : BusLabel B),
      ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u = if r = a₀ then W₀ᴴ a₁ x else 0 := by
    intro a₁ x r
    have h1 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
        ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u := by
      have hLHS : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
          ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * O s u * (∑ z : Qubit, W₀ y z * star (W₀ x z)) := by
        simp_rw [hg₀_col, Finset.sum_mul]
        trans ∑ y : Qubit, ∑ s : BusLabel B, ∑ z : Qubit, star (g₀ (y, s) (a₁, r)) * (w₀ s * W₀ y z) * star (W₀ x z)
        · trans ∑ y : Qubit, ∑ z : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * (w₀ s * W₀ y z) * star (W₀ x z)
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by simp [O, singleEdgeBasisO]; ring
      rw [hLHS, Finset.sum_eq_single x]
      · have hW1 : ∑ z : Qubit, W₀ x z * star (W₀ x z) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₀R x) x
        simp_rw [hW1, mul_one]
      · intro y _ hy
        have hW0 : ∑ z : Qubit, W₀ y z * star (W₀ x z) = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hy] using congrFun (congrFun hW₀R y) x
        simp_rw [hW0, mul_zero, Finset.sum_const_zero]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    have h2 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀)) * star (W₀ x z) =
        if r = a₀ then W₀ᴴ a₁ x else 0 := by
      have hG : ∀ z : Qubit, ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * g₀ (y, s) (z, a₀) =
          if a₁ = z ∧ r = a₀ then 1 else 0 := fun z => by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using congrFun (congrFun hg₀U.1 (a₁, r)) (z, a₀)
      simp_rw [hG]
      rw [Finset.sum_eq_single a₁]
      · by_cases hr : r = a₀ <;> simp [hr, Matrix.conjTranspose_apply]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    exact h1.symm.trans h2
  have hg₀H_v : ∀ (a₁ x : Qubit) (r : BusLabel B),
      ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v = O r c₁ * W₁ᴴ a₁ x := by
    intro a₁ x r
    have h1 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
        (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) =
        ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v := by
      have hLHS : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
          (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) =
          ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * O s v * (∑ z : Qubit, W₁ y z * star (W₁ x z)) := by
        dsimp only [O]
        simp_rw [hg₀_c1, Finset.sum_mul]
        trans ∑ y : Qubit, ∑ s : BusLabel B, ∑ z : Qubit, star (g₀ (y, s) (a₁, r)) * (O s v * W₁ y z) * star (W₁ x z)
        · trans ∑ y : Qubit, ∑ z : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) * (O s v * W₁ y z) * star (W₁ x z)
          · rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun y _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun s _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => by ring
      rw [hLHS, Finset.sum_eq_single x]
      · have hW1 : ∑ z : Qubit, W₁ x z * star (W₁ x z) = 1 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hW₁R x) x
        simp_rw [hW1, mul_one]
      · intro y _ hy
        have hW0 : ∑ z : Qubit, W₁ y z * star (W₁ x z) = 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hy] using congrFun (congrFun hW₁R y) x
        simp_rw [hW0, mul_zero, Finset.sum_const_zero]
      · intro hm; exact (hm (Finset.mem_univ x)).elim
    have h2 : ∑ z : Qubit, (∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
        (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁)) * star (W₁ x z) = O r c₁ * W₁ᴴ a₁ x := by
      have hG : ∀ z : Qubit, ∑ y : Qubit, ∑ s : BusLabel B, star (g₀ (y, s) (a₁, r)) *
          (g₀ * ((1 : QMat) ⊗ₖ O)) (y, s) (z, c₁) = (if a₁ = z then 1 else 0) * O r c₁ := fun z => by
        have hProd : g₀ᴴ * (g₀ * ((1 : QMat) ⊗ₖ O)) = (1 : QMat) ⊗ₖ O := by
          rw [← Matrix.mul_assoc, hg₀U.1, Matrix.one_mul]
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] using congrFun (congrFun hProd (a₁, r)) (z, c₁)
      simp_rw [hG]
      rw [Finset.sum_eq_single a₁]
      · simp [Matrix.conjTranspose_apply]
      · intro z _ hz; simp [Ne.symm hz]
      · intro hm; exact (hm (Finset.mem_univ a₁)).elim
    exact h1.symm.trans h2
  -- Compute `V` on `a₀` and on `O c₁`:
  let Q : QMat := W₀ᴴ * W₁
  have hQU : Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 := by
    constructor
    · calc Qᴴ * Q = W₁ᴴ * (W₀ * W₀ᴴ) * W₁ := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW₀R, Matrix.mul_one, hW₁L]
    · calc Q * Qᴴ = W₀ᴴ * (W₁ * W₁ᴴ) * W₀ := by simp [Q, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = 1 := by rw [hW₁R, Matrix.mul_one, hW₀L]
  have hV_a0 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
      V ((a₁, b₁), r) ((a₂, b₂), a₀) =
      (if r = a₀ then (1 : QMat) a₁ a₂ * A₀ b₁ b₂ else 0) + O r c₁ * Qᴴ a₁ a₂ * B₀ b₁ b₂ := fun a₁ b₁ a₂ b₂ r => by
    have hV_eq : V = (localLiftA g₀)ᴴ * (localLiftB h * localLiftA g₀) := by simp [V, Matrix.mul_assoc]
    rw [hV_eq]
    let M : Gate B := localLiftB h * localLiftA g₀
    change ((localLiftA g₀)ᴴ * M) ((a₁, b₁), r) ((a₂, b₂), a₀) = _
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    trans ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
        M ((x, b₁), s) ((a₂, b₂), a₀)
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single b₁]
      · simp only [↓reduceIte, one_mul]
      · intro y _ hy; refine Finset.sum_eq_zero fun s _ => by simp [hy]
      · intro hm; exact (hm (Finset.mem_univ b₁)).elim
    · dsimp only [M]
      simp_rw [hhg₀_a0]
      have hSplit : ∀ x : Qubit,
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (W₀ x a₂ * (O s u * A₀ b₁ b₂ + O s v * B₀ b₁ b₂))) =
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u) * W₀ x a₂ * A₀ b₁ b₂ +
          (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v) * W₀ x a₂ * B₀ b₁ b₂ := fun x => by
        simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s _ => by ring
      simp_rw [hSplit, hg₀H_u, hg₀H_v, Finset.sum_add_distrib]
      congr 1
      · by_cases hr : r = a₀
        · subst hr; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun hW₀L a₁) a₂
        · simp [hr]
      · rw [← Finset.sum_mul]; congr 1
        have hQH : star (Q a₂ a₁) = (W₁ᴴ * W₀) a₁ a₂ := by
          have h1 := congrFun (congrFun (by simp [Q, Matrix.conjTranspose_mul] : Qᴴ = W₁ᴴ * W₀) a₁) a₂
          simpa [Matrix.conjTranspose_apply] using h1
        rw [hQH]
        simp only [Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by ring
  have hV_c1 : ∀ (a₁ b₁ a₂ b₂ : Qubit) (r : BusLabel B),
      (∑ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁) =
      (if r = a₀ then Q a₁ a₂ * A₁ b₁ b₂ else 0) + O r c₁ * (1 : QMat) a₁ a₂ * B₁ b₁ b₂ := fun a₁ b₁ a₂ b₂ r => by
    have hV_eq : V = (localLiftA g₀)ᴴ * (localLiftB h * localLiftA g₀) := by simp [V, Matrix.mul_assoc]
    have h1 : (∑ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁) =
        ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
          (∑ l : BusLabel B, (localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁) := by
      have hT : ∀ l : BusLabel B, V ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁ =
          ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
            ((localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁) := fun l => by
        rw [hV_eq]
        let M : Gate B := localLiftB h * localLiftA g₀
        change ((localLiftA g₀)ᴴ * M) ((a₁, b₁), r) ((a₂, b₂), l) * O l c₁ =
          ∑ x : Qubit, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (M ((x, b₁), s) ((a₂, b₂), l) * O l c₁)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftA_apply,
          Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp only [↓reduceIte, one_mul, Finset.sum_mul]
          refine Finset.sum_congr rfl fun s _ => by ring
        · intro y _ hy; exact Finset.sum_eq_zero (fun s _ => by simp [hy])
        · intro hm; exact (hm (Finset.mem_univ b₁)).elim
      simp_rw [hT]
      trans ∑ x : Qubit, ∑ l : BusLabel B, ∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) *
          ((localLiftB h * localLiftA g₀) ((x, b₁), s) ((a₂, b₂), l) * O l c₁)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s _ => by rw [← Finset.mul_sum]
    rw [h1]
    simp_rw [hhg₀_c1]
    have hSplit : ∀ x : Qubit,
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * (W₁ x a₂ * (O s u * A₁ b₁ b₂ + O s v * B₁ b₁ b₂))) =
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s u) * W₁ x a₂ * A₁ b₁ b₂ +
        (∑ s : BusLabel B, star (g₀ (x, s) (a₁, r)) * O s v) * W₁ x a₂ * B₁ b₁ b₂ := fun x => by
      simp_rw [Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => by ring
    simp_rw [hSplit, hg₀H_u, hg₀H_v, Finset.sum_add_distrib]
    congr 1
    · by_cases hr : r = a₀
      · subst hr; simp only [↓reduceIte, ← Finset.sum_mul]; congr 1
      · simp [hr]
    · rw [← Finset.sum_mul]; congr 1
      have hW1 : ∑ x : Qubit, W₁ᴴ a₁ x * W₁ x a₂ = (1 : QMat) a₁ a₂ := by
        simpa [Matrix.mul_apply] using congrFun (congrFun hW₁L a₁) a₂
      rw [← hW1, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
  have hOa0 : O a₀ c₁ = 0 := by
    simp only [O, singleEdgeBasisO]
    by_cases hcu : c₁ = u
    · subst hcu; simp [hw₀_supp a₀ ha₀u ha₀v]
    · by_cases hcv : c₁ = v
      · subst hcv; simp [hcu, ha₀u, ha₀v]
      · simp [hcu, hcv, hc₁a₀.symm]
  have hOc1_norm : ∑ r : BusLabel B, O r c₁ * star (O r c₁) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using congrFun (congrFun hOL c₁) c₁
  -- Step 5: Plug `hV_a0, hV_c1` into `hV_ann1` to get `((1 ⊗ A₀) ω (Qᴴ ⊗ A₁ᴴ)) + ((Qᴴ ⊗ B₀) ω (1 ⊗ B₁ᴴ)) = 0`,
  -- hence `(Qᴴ ⊗ 1) * ω = ω * (Qᴴ ⊗ 1)`, so `Qᴴ = α • 1` by `scalar_of_commute_siteA`!
  have hV_ptr_eq : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ X₀₁) * Vᴴ) =
      ((1 : QMat) ⊗ₖ A₀) * ctx.ω.matrix * (Qᴴ ⊗ₖ A₁ᴴ) +
      (Qᴴ ⊗ₖ B₀) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ B₁ᴴ) := by
    ext ⟨p₁, q₁⟩ ⟨p₂, q₂⟩
    simp only [partialTraceRight, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.kroneckerMap_apply, X₀₁,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    have hIn : ∀ (r : BusLabel B) (y₁ y₂ : Qubit) (l : BusLabel B),
        (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
          V ((p₁, q₁), r) ((x₁, x₂), m) * (ctx.ω.matrix (x₁, x₂) (y₁, y₂) * (if m = a₀ then star (O l c₁) else 0))) =
        (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) * star (O l c₁) := by
      intro r y₁ y₂ l
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun x₂ _ => ?_
      rw [Finset.sum_eq_single a₀]
      · simp [mul_assoc]
      · intro m _ hm; simp [hm]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
    simp_rw [hIn]
    have hRow : ∀ r : BusLabel B,
        (∑ y₁ : Qubit, ∑ y₂ : Qubit, ∑ l : BusLabel B,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) *
            star (O l c₁) * star (V ((p₂, q₂), r) ((y₁, y₂), l))) =
        (if r = a₀ then (((1 : QMat) ⊗ₖ A₀) * ctx.ω.matrix * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) else 0) +
        (O r c₁ * star (O r c₁)) * ((Qᴴ ⊗ₖ B₀) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ B₁ᴴ)) (p₁, q₁) (p₂, q₂) := by
      intro r
      trans ∑ y₁ : Qubit, ∑ y₂ : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, V ((p₁, q₁), r) ((x₁, x₂), a₀) * ctx.ω.matrix (x₁, x₂) (y₁, y₂)) *
          star (∑ l : BusLabel B, V ((p₂, q₂), r) ((y₁, y₂), l) * O l c₁)
      · refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
        simp only [star_sum, star_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ => by ring
      · simp_rw [hV_a0, hV_c1]
        by_cases hr : r = a₀
        · subst hr
          simp only [↓reduceIte, hOa0, zero_mul, add_zero, star_zero, star_mul, Matrix.mul_apply,
            Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          simp_rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by ring
        · simp only [hr, ↓reduceIte, zero_add, star_mul, Matrix.mul_apply, Matrix.kroneckerMap_apply,
            Matrix.conjTranspose_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => Finset.sum_congr rfl fun y₂ _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x₁ _ => Finset.sum_congr rfl fun x₂ _ => by
            have h1 : star ((1 : QMat) p₂ y₁) = (1 : QMat) y₁ p₂ := by
              by_cases h : p₂ = y₁ <;> simp [h, Ne.symm, Matrix.one_apply]
            rw [h1]; ring
    simp_rw [hRow, Finset.sum_add_distrib, ← Finset.sum_mul, hOc1_norm, one_mul]
    have hS1 : (∑ r : BusLabel B, if r = a₀ then (((1 : QMat) ⊗ₖ A₀) * ctx.ω.matrix * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) else 0) =
        (((1 : QMat) ⊗ₖ A₀) * ctx.ω.matrix * (Qᴴ ⊗ₖ A₁ᴴ)) (p₁, q₁) (p₂, q₂) := by
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro r _ hr; simp [hr]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
    rw [hS1]
    simp [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  rw [hV_ptr_eq, hA0_v, hA1_v, hB0_v, hB1_v] at hV_ann1
  have hComm : (Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix = ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat)) := by
    have hEq1 : (v00 * star v01) • (((1 : QMat) ⊗ₖ U₀) *
        (ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix) * ((1 : QMat) ⊗ₖ U₀ᴴ)) = 0 := by
      have hT1 : ((1 : QMat) ⊗ₖ (v00 • U₀)) * ctx.ω.matrix * (Qᴴ ⊗ₖ (v01 • U₀)ᴴ) =
          (v00 * star v01) • (((1 : QMat) ⊗ₖ U₀) * (ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat))) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
        have hK1 : (1 : QMat) ⊗ₖ (v00 • U₀) = v00 • ((1 : QMat) ⊗ₖ U₀) := by
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        have hK2 : Qᴴ ⊗ₖ (v01 • U₀)ᴴ = star v01 • ((Qᴴ ⊗ₖ (1 : QMat)) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
          rw [Matrix.conjTranspose_smul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hK1, hK2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star v01)]
        simp [Matrix.mul_assoc]
      have hT2 : (Qᴴ ⊗ₖ (v10 • U₀)) * ctx.ω.matrix * ((1 : QMat) ⊗ₖ (v11 • U₀)ᴴ) =
          (v10 * star v11) • (((1 : QMat) ⊗ₖ U₀) * ((Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix) * ((1 : QMat) ⊗ₖ U₀ᴴ)) := by
        have hK1 : Qᴴ ⊗ₖ (v10 • U₀) = v10 • (((1 : QMat) ⊗ₖ U₀) * (Qᴴ ⊗ₖ (1 : QMat))) := by
          rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        have hK2 : (1 : QMat) ⊗ₖ (v11 • U₀)ᴴ = star v11 • ((1 : QMat) ⊗ₖ U₀ᴴ) := by
          rw [Matrix.conjTranspose_smul]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]; ring
        rw [hK1, hK2, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star v11)]
        simp [Matrix.mul_assoc]
      rw [hT1, hT2, hv_opp, neg_smul] at hV_ann1
      rw [Matrix.mul_sub, Matrix.sub_mul, smul_sub]
      simpa [sub_eq_add_neg] using hV_ann1
    have hMat0 := (smul_eq_zero.mp hEq1).resolve_left hv_prod_ne
    have hConj := congrArg (fun M => ((1 : QMat) ⊗ₖ U₀ᴴ) * M * ((1 : QMat) ⊗ₖ U₀)) hMat0
    simp only [Matrix.mul_zero, Matrix.zero_mul] at hConj
    have hCancel : ((1 : QMat) ⊗ₖ U₀ᴴ) * (((1 : QMat) ⊗ₖ U₀) *
        (ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix) * ((1 : QMat) ⊗ₖ U₀ᴴ)) *
        ((1 : QMat) ⊗ₖ U₀) = ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix := by
      have hUL : ((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hU0L, Matrix.one_kronecker_one]
      calc _ = (((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀)) *
              (ctx.ω.matrix * (Qᴴ ⊗ₖ (1 : QMat)) - (Qᴴ ⊗ₖ (1 : QMat)) * ctx.ω.matrix) *
              (((1 : QMat) ⊗ₖ U₀ᴴ) * ((1 : QMat) ⊗ₖ U₀)) := by simp [Matrix.mul_assoc]
        _ = _ := by rw [hUL, Matrix.one_mul, Matrix.mul_one]
    rw [hCancel] at hConj
    exact (sub_eq_zero.mp hConj).symm
  obtain ⟨α, hQH_sc⟩ := scalar_of_commute_siteA hFullA hComm
  have hα_ne : α ≠ 0 := by
    intro h0; rw [h0, zero_smul] at hQH_sc
    have h1 := hQU.2; rw [hQH_sc, Matrix.mul_zero] at h1
    exact zero_ne_one (congrFun (congrFun h1 0) 0)
  have hQ_sc : Q = star α • (1 : QMat) := by
    calc Q = (Qᴴ)ᴴ := (Matrix.conjTranspose_conjTranspose Q).symm
      _ = star α • (1 : QMat) := by rw [hQH_sc, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  -- Step 6: Evaluate `hV_ann2 : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = 0` to get `α * v00 * star v01 = 0`, contradiction!
  have hTr_val : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace = α * (v00 * star v01) := by
    have hS : (compressedEffect ctx.ω.matrix V a₀ * X₀₁).trace =
        ∑ l : BusLabel B, compressedEffect ctx.ω.matrix V a₀ l a₀ * star (O l c₁) := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, X₀₁]
      rw [Finset.sum_comm]
      rw [Finset.sum_eq_single a₀]
      · refine Finset.sum_congr rfl fun l _ => by simp
      · intro k _ hk; refine Finset.sum_eq_zero fun l _ => by simp [hk]
      · intro hm; exact (hm (Finset.mem_univ a₀)).elim
    rw [hS]
    have hInner : ∀ (p q : Path) (l : BusLabel B),
        (Vᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single a₀ a₀ (1 : ℂ)) * V) (q, l) (p, a₀) =
        ∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀) := by
      intro p q l
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Matrix.single, Matrix.of_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      trans ∑ a : Qubit, ∑ b : Qubit,
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ m : BusLabel B,
            star (V ((x₁, x₂), m) (q, l)) * ((if x₁ = a ∧ x₂ = b then (1 : ℂ) else 0) * (if a₀ = m ∧ True then 1 else 0))) *
          V ((a, b), a₀) (p, a₀)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_eq_single a₀]
        · simp
        · intro k _ hk
          rw [Finset.sum_eq_zero (fun x₁ _ => Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun m _ => by simp [Ne.symm hk]),
            zero_mul]
        · intro hm; exact (hm (Finset.mem_univ a₀)).elim
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        congr 1
        rw [Finset.sum_eq_single a]
        · rw [Finset.sum_eq_single b]
          · rw [Finset.sum_eq_single a₀]
            · simp
            · intro m _ hm; simp [Ne.symm hm]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · intro x₂ _ hx2; refine Finset.sum_eq_zero fun m _ => by simp [hx2]
          · intro hm; exact (hm (Finset.mem_univ b)).elim
        · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun m _ => by simp [hx1]
        · intro hm; exact (hm (Finset.mem_univ a)).elim
    simp_rw [compressedEffect, hInner]
    trans ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
        ∑ a : Qubit, ∑ b : Qubit,
          star (∑ l : BusLabel B, V ((a, b), a₀) (q, l) * O l c₁) * V ((a, b), a₀) (p, a₀)
    · simp_rw [Finset.sum_mul]
      trans ∑ p : Path, ∑ l : BusLabel B, ∑ q : Path,
          ctx.ω.matrix p q * (∑ a : Qubit, ∑ b : Qubit, star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
      · rw [Finset.sum_comm]
      · refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        trans ∑ a : Qubit, ∑ b : Qubit, ∑ l : BusLabel B,
            ctx.ω.matrix p q * (star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
        · trans ∑ a : Qubit, ∑ l : BusLabel B, ∑ b : Qubit,
              ctx.ω.matrix p q * (star (V ((a, b), a₀) (q, l)) * V ((a, b), a₀) (p, a₀)) * star (O l c₁)
          · simp_rw [Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
          · refine Finset.sum_congr rfl fun a _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
    · simp only [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      simp only [hV_c1, hV_a0, hOa0, zero_mul, add_zero, ↓reduceIte, hA0_v, hA1_v, hQ_sc,
        Matrix.smul_apply, smul_eq_mul, star_mul, star_star]
      have hSum : ∑ p₁ : Qubit, ∑ p₂ : Qubit, ∑ q₁ : Qubit, ∑ q₂ : Qubit,
          ctx.ω.matrix (p₁, p₂) (q₁, q₂) *
            ∑ a : Qubit, ∑ b : Qubit,
              (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a q₁) * α)) *
              ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) =
          α * (v00 * star v01) * (∑ p₁ : Qubit, ∑ p₂ : Qubit, ctx.ω.matrix (p₁, p₂) (p₁, p₂)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₂ _ => ?_
        rw [Finset.sum_eq_single p₁]
        · rw [Finset.sum_eq_single p₂]
          · have hIn : ∑ a : Qubit, ∑ b : Qubit,
                (star (U₀ b p₂) * star v01 * (star ((1 : QMat) a p₁) * α)) *
                ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = α * (v00 * star v01) := by
              rw [Finset.sum_eq_single p₁]
              · have hU1 : ∑ b : Qubit, star (U₀ b p₂) * U₀ b p₂ = 1 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU0L p₂) p₂
                calc ∑ b : Qubit, (star (U₀ b p₂) * star v01 * (star ((1 : QMat) p₁ p₁) * α)) *
                        ((1 : QMat) p₁ p₁ * (v00 * U₀ b p₂))
                    = α * (v00 * star v01) * ∑ b : Qubit, star (U₀ b p₂) * U₀ b p₂ := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp; ring
                  _ = α * (v00 * star v01) := by rw [hU1, mul_one]
              · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            rw [hIn]; ring
          · intro q₂ _ hq2
            have hIn : ∑ a : Qubit, ∑ b : Qubit,
                (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a p₁) * α)) *
                ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = 0 := by
              rw [Finset.sum_eq_single p₁]
              · have hU0 : ∑ b : Qubit, star (U₀ b q₂) * U₀ b p₂ = 0 := by
                  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, hq2] using congrFun (congrFun hU0L q₂) p₂
                calc ∑ b : Qubit, (star (U₀ b q₂) * star v01 * (star ((1 : QMat) p₁ p₁) * α)) *
                        ((1 : QMat) p₁ p₁ * (v00 * U₀ b p₂))
                    = α * (v00 * star v01) * ∑ b : Qubit, star (U₀ b q₂) * U₀ b p₂ := by
                        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by simp; ring
                  _ = 0 := by rw [hU0, mul_zero]
              · intro a _ ha; refine Finset.sum_eq_zero fun b _ => by simp [ha]
              · intro hm; exact (hm (Finset.mem_univ p₁)).elim
            rw [hIn, mul_zero]
          · intro hm; exact (hm (Finset.mem_univ p₂)).elim
        · intro q₁ _ hq1; refine Finset.sum_eq_zero fun q₂ _ => ?_
          have hIn : ∑ a : Qubit, ∑ b : Qubit,
              (star (U₀ b q₂) * star v01 * (star ((1 : QMat) a q₁) * α)) *
              ((1 : QMat) a p₁ * (v00 * U₀ b p₂)) = 0 :=
            Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
              by_cases hap : a = p₁
              · subst hap; simp [Ne.symm hq1]
              · simp [hap]
          rw [hIn, mul_zero]
        · intro hm; exact (hm (Finset.mem_univ p₁)).elim
      rw [hSum]
      have hTr1 : ∑ p₁ : Qubit, ∑ p₂ : Qubit, ctx.ω.matrix (p₁, p₂) (p₁, p₂) = 1 := by
        simpa [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)] using ctx.ω.trace_one
      rw [hTr1, mul_one]
  rw [hTr_val] at hV_ann2
  exact mul_ne_zero hα_ne hv_prod_ne hV_ann2

/-- **Subbranch B2 — All `.siteB` Gates are Bus-Monomial in Basis `O`:**
Combines `siteB_inact_col_mono_O` (on `h` and `hᴴ`) with `siteB_blockUV_mono_O` to show that
EVERY `.siteB` gate `h` (`localLiftB h ∈ ctx.G ∧ (localLiftB h)ᴴ ∈ ctx.G`) satisfies
`IsBusMonomialInBasis (singleEdgeBasisO u v w₀) (localLiftB h)`! -/
lemma siteB_isBusMonomialInBasis_O (ctx : QuantumContext B)
    (hFullA : HasFullAliceSliceSpan ctx.ω.matrix) (hFullB : HasFullBobSliceSpan ctx.ω.matrix)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (u v a₀ c₁ : BusLabel B) (huv : u ≠ v) (ha₀u : a₀ ≠ u) (ha₀v : a₀ ≠ v) (hc₁a₀ : c₁ ≠ a₀)
    (hSE : ∀ i j : BusLabel B, H i j ≠ 0 → (i = u ∧ j = v) ∨ (i = v ∧ j = u))
    (g₀ : SiteGate B) (hg₀ : localLiftA g₀ ∈ ctx.G) (hg₀H : (localLiftA g₀)ᴴ ∈ ctx.G)
    (w₀ : BusLabel B → ℂ) (W₀ W₁ : QMat)
    (hw₀_unit : star w₀ ⬝ᵥ w₀ = 1) (hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0)
    (hW₀L : W₀ᴴ * W₀ = 1) (hW₁L : W₁ᴴ * W₁ = 1)
    (hg₀_col : ∀ (p q : Qubit) (r : BusLabel B), g₀ (p, r) (q, a₀) = w₀ r * W₀ p q)
    (hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
      (g₀ * ((1 : QMat) ⊗ₖ singleEdgeBasisO u v w₀)) (p, r) (q, c₁) =
        singleEdgeBasisO u v w₀ r v * W₁ p q)
    (h : SiteGate B) (hh : localLiftB h ∈ ctx.G) (hhH : (localLiftB h)ᴴ ∈ ctx.G) :
    IsBusMonomialInBasis (singleEdgeBasisO u v w₀) (localLiftB h) := by
  let O := singleEdgeBasisO u v w₀
  have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀_unit hw₀_supp
  let H_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * h * ((1 : QMat) ⊗ₖ O)
  have hhU : hᴴ * h = 1 ∧ h * hᴴ = 1 := by
    have h1 := ctx.hG_unit _ hh
    have hEq1 : localLiftB (hᴴ * h) = (localLiftB h)ᴴ * localLiftB h := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]
      ext ⟨⟨a₁, b₁⟩, m₁⟩ ⟨⟨a₂, b₂⟩, m₂⟩
      simp only [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.mul_apply,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      symm
      by_cases ha : a₁ = a₂
      · subst ha; simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single a₁]
        · simp [Fintype.sum_prod_type]
        · intro x _ hx; refine Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      · simp only [ha, ↓reduceIte, zero_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun k _ => ?_
        by_cases h1 : a₁ = x
        · subst h1; simp [ha]
        · simp [h1]
    have hL : hᴴ * h = 1 := by
      ext ⟨b₁, m₁⟩ ⟨b₂, m₂⟩
      have h0 := congrFun (congrFun (hEq1.trans h1.1) ((0, b₁), m₁)) ((0, b₂), m₂)
      simpa [HeadlineShadowGQFTExclusion.localLiftB_apply, Matrix.one_apply] using h0
    exact ⟨hL, mul_eq_one_comm.mp hL⟩
  have hH_OU : H_Oᴴ * H_O = 1 ∧ H_O * H_Oᴴ = 1 := by
    have hOL' : ((1 : QMat) ⊗ₖ Oᴴ) * ((1 : QMat) ⊗ₖ O) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOL, Matrix.one_kronecker_one]
    have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
    constructor
    · calc H_Oᴴ * H_O = ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * h * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (hᴴ * h) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.1, Matrix.mul_one, hOL']
    · calc H_O * H_Oᴴ = ((1 : QMat) ⊗ₖ Oᴴ) * h * (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * hᴴ * ((1 : QMat) ⊗ₖ O) := by
            simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
        _ = ((1 : QMat) ⊗ₖ Oᴴ) * (h * hᴴ) * ((1 : QMat) ⊗ₖ O) := by rw [hOR']; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hhU.2, Matrix.mul_one, hOL']
  -- Helper: lift a bus-monomial factorization of `H_O` to `IsBusMonomialInBasis O (localLiftB h)`!
  have hLift : (∃ (σ : Equiv.Perm (BusLabel B)) (C : BusLabel B → QMat),
      ∀ (p q : Qubit) (r j : BusLabel B), H_O (p, r) (q, j) = if r = σ j then C j p q else 0) →
      IsBusMonomialInBasis O (localLiftB h) := by
    rintro ⟨σ, C, hEq⟩
    refine ⟨σ, fun _ => 1, C, fun a₁ b₁ a₂ b₂ r j => ?_⟩
    have hMat : (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftB h * ((1 : CMatrix Path Path) ⊗ₖ O))
        ((a₁, b₁), r) ((a₂, b₂), j) = (if a₁ = a₂ then 1 else 0) * H_O (b₁, r) (b₂, j) := by
      simp only [H_O, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
        HeadlineShadowGQFTExclusion.localLiftB_apply, Prod.mk.injEq,
        Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
      have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
          (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
            ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O k r)) *
              ((if x₁ = y₁ then (1 : ℂ) else 0) * h (x₂, k) (y₂, l))) =
          if a₁ = y₁ then ∑ k : BusLabel B, star (O k r) * h (b₁, k) (y₂, l) else 0 := by
        intro y₁ y₂ l
        rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · by_cases ha : a₁ = y₁ <;> simp [ha]
          · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx2]
          · intro hm; exact (hm (Finset.mem_univ b₁)).elim
        · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx1]
        · intro hm; exact (hm (Finset.mem_univ a₁)).elim
      simp_rw [hS1]
      rw [Finset.sum_eq_single a₂]
      · rw [Finset.sum_eq_single b₂]
        · by_cases ha : a₁ = a₂
          · subst ha
            simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
            symm
            rw [Finset.sum_eq_single b₂]
            · refine Finset.sum_congr rfl fun l _ => ?_
              simp only [↓reduceIte, one_mul]; congr 1
              rw [Finset.sum_eq_single b₁]
              · simp
              · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
          · simp [ha]
        · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by simp [hy2]
        · intro hm; exact (hm (Finset.mem_univ b₂)).elim
      · intro y₁ _ hy1; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy1]
      · intro hm; exact (hm (Finset.mem_univ a₂)).elim
    rw [hMat, hEq]
    by_cases hr : r = σ j <;> simp [hr, Matrix.one_apply]
  apply hLift
  -- Apply `siteB_inact_col_mono_O` to `h` (every inactive column of `H_O` is single-row unitary)
  -- AND to `hᴴ` (every inactive row of `H_O` is single-column unitary)!
  have hColInact : ∀ j : BusLabel B, j ≠ u → j ≠ v →
      ∃ (r_j : BusLabel B) (U_j : QMat), (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
        ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 :=
    siteB_inact_col_mono_O ctx hFullB H hH hd hne hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h hh hhH
  have hRowInact : ∀ r : BusLabel B, r ≠ u → r ≠ v →
      ∃ (j_r : BusLabel B) (V_r : QMat), (V_rᴴ * V_r = 1 ∧ V_r * V_rᴴ = 1) ∧
        ∀ (p q : Qubit) (j : BusLabel B), H_O (p, r) (q, j) = if j = j_r then V_r p q else 0 := by
    intro r hru hrv
    have hhH_mem : localLiftB hᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQFTExclusion.localLiftB_conjTranspose]; exact hhH
    have hhH_adj : (localLiftB hᴴ)ᴴ ∈ ctx.G := by
      rw [HeadlineShadowGQFTExclusion.localLiftB_conjTranspose, Matrix.conjTranspose_conjTranspose]; exact hh
    obtain ⟨j_r, U_r, hUrU, hEq⟩ := siteB_inact_col_mono_O ctx hFullB H hH hd hne hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
      g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 hᴴ hhH_mem hhH_adj r hru hrv
    refine ⟨j_r, U_rᴴ, ⟨by simpa using hUrU.2, by simpa using hUrU.1⟩, fun p q j => ?_⟩
    have hH_OH : ((1 : QMat) ⊗ₖ Oᴴ) * hᴴ * ((1 : QMat) ⊗ₖ O) = H_Oᴴ := by
      simp [H_O, Matrix.conjTranspose_mul, kronecker_conjTranspose, Matrix.mul_assoc]
    have h1 := hEq q p j
    rw [hH_OH, Matrix.conjTranspose_apply] at h1
    have h2 := congrArg star h1
    simp only [star_star] at h2
    rw [h2]
    by_cases hj : j = j_r <;> simp [hj, Matrix.conjTranspose_apply]
  -- Helper: if ALL columns `j` (except at most one `j_last`) are single-row unitary, we're done!
  -- Even simpler: prove directly that EVERY column `j` of `H_O` is single-row unitary (`∀ j, ∃ r_j U_j, ...`),
  -- and then `r_j` is a bijection on `BusLabel B`!
  have hRowFill : ∀ (r j : BusLabel B) (U : QMat), U * Uᴴ = 1 →
      (∀ p q, H_O (p, r) (q, j) = U p q) → ∀ (p q : Qubit) (k : BusLabel B), k ≠ j → H_O (p, r) (q, k) = 0 := by
    intro r j U hUR hEq p q k hkj
    have hSumJ : ∑ q' : Qubit, Complex.normSq (H_O (p, r) (q', j)) = 1 := by
      have h1 := congrFun (congrFun hUR p) p
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ q', (U p q' * star (U p q')).re = Complex.normSq (U p q') := fun q' => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ q' : Qubit, Complex.normSq (U p q') = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun q' _ => by rw [hEq]
    have hRow1 : ∑ q' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p, r) (q', l)) = 1 := by
      have h1 := congrFun (congrFun hH_OU.2 (p, r)) (p, r)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (q' : Qubit) (l : BusLabel B), (H_O (p, r) (q', l) * star (H_O (p, r) (q', l))).re =
          Complex.normSq (H_O (p, r) (q', l)) := fun q' l => by
        rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ q' : Qubit, ∑ l : BusLabel B,
        (if l = j then 0 else Complex.normSq (H_O (p, r) (q', l))) = 0 := by
      have hSplit : ∑ q' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p, r) (q', l)) =
          (∑ q' : Qubit, Complex.normSq (H_O (p, r) (q', j))) +
          (∑ q' : Qubit, ∑ l : BusLabel B, if l = j then 0 else Complex.normSq (H_O (p, r) (q', l))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ j)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun q' _ => Finset.sum_nonneg fun l _ => by
      by_cases hl : l = j <;> simp [hl, Complex.normSq_nonneg])).mp hRest0 q (Finset.mem_univ q)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by
      by_cases hl : l = j <;> simp [hl, Complex.normSq_nonneg])).mp h0 k (Finset.mem_univ k)
    simp only [hkj, ↓reduceIte] at h1
    exact Complex.normSq_eq_zero.mp h1
  have hColFill : ∀ (r j : BusLabel B) (V : QMat), Vᴴ * V = 1 →
      (∀ p q, H_O (p, r) (q, j) = V p q) → ∀ (p q : Qubit) (s : BusLabel B), s ≠ r → H_O (p, s) (q, j) = 0 := by
    intro r j V hVL hEq p q s hsr
    have hSumR : ∑ p' : Qubit, Complex.normSq (H_O (p', r) (q, j)) = 1 := by
      have h1 := congrFun (congrFun hVL q) q
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ p', (star (V p' q) * V p' q).re = Complex.normSq (V p' q) := fun p' => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      have hW : ∑ p' : Qubit, Complex.normSq (V p' q) = 1 := by simpa [Complex.re_sum, hT] using hRe
      rw [← hW]; refine Finset.sum_congr rfl fun p' _ => by rw [hEq]
    have hCol1 : ∑ p' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p', l) (q, j)) = 1 := by
      have h1 := congrFun (congrFun hH_OU.1 (q, j)) (q, j)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
      have hRe := congrArg Complex.re h1
      have hT : ∀ (p' : Qubit) (l : BusLabel B), (star (H_O (p', l) (q, j)) * H_O (p', l) (q, j)).re =
          Complex.normSq (H_O (p', l) (q, j)) := fun p' l => by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.ofReal_re]
      simpa [Complex.re_sum, hT] using hRe
    have hRest0 : ∑ p' : Qubit, ∑ l : BusLabel B,
        (if l = r then 0 else Complex.normSq (H_O (p', l) (q, j))) = 0 := by
      have hSplit : ∑ p' : Qubit, ∑ l : BusLabel B, Complex.normSq (H_O (p', l) (q, j)) =
          (∑ p' : Qubit, Complex.normSq (H_O (p', r) (q, j))) +
          (∑ p' : Qubit, ∑ l : BusLabel B, if l = r then 0 else Complex.normSq (H_O (p', l) (q, j))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun p' _ => ?_
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
        congr 1
        rw [← Finset.sum_erase_add _ _ (Finset.mem_univ r)]
        simp only [↓reduceIte, add_zero]
        refine Finset.sum_congr rfl fun l hl => by simp [(Finset.mem_erase.mp hl).1]
      linarith
    have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun p' _ => Finset.sum_nonneg fun l _ => by
      by_cases hl : l = r <;> simp [hl, Complex.normSq_nonneg])).mp hRest0 p (Finset.mem_univ p)
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun l _ => by
      by_cases hl : l = r <;> simp [hl, Complex.normSq_nonneg])).mp h0 s (Finset.mem_univ s)
    simp only [hsr, ↓reduceIte] at h1
    exact Complex.normSq_eq_zero.mp h1
  -- Show EVERY column `j` of `H_O` is supported on a single row `r_j` with a unitary block `U_j`!
  have hAllCols : ∀ j : BusLabel B, ∃ (r_j : BusLabel B) (U_j : QMat),
      (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
      ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
    -- Split on whether SOME inactive row `r₁ ∉ {u, v}` maps from `{u, v}` (equivalently, some inactive column maps into `{u, v}`)!
    by_cases hExRowUV : ∃ r₁ : BusLabel B, r₁ ≠ u ∧ r₁ ≠ v ∧
        ∃ (p q : Qubit) (j₁ : BusLabel B), (j₁ = u ∨ j₁ = v) ∧ H_O (p, r₁) (q, j₁) ≠ 0
    · -- Some inactive row `r₁` is supported on a single column `j₁ ∈ {u, v}` (unitary block `V₁`)!
      -- Therefore column `j₁` is supported ONLY on row `r₁` (by `hColFill`)!
      -- That means ALL columns except the ONE other column `j₂ ∈ {u, v} \ {j₁}` are single-row unitary!
      -- And by `unitary` completion (same 30 lines as `siteA`), column `j₂` is ALSO single-row unitary!!
      obtain ⟨r₁, hr1u, hr1v, p₁, q₁, j₁, hj1_uv, hne1⟩ := hExRowUV
      obtain ⟨j_r1, V₁, hV1U, hR1⟩ := hRowInact r₁ hr1u hr1v
      have hj1_eq : j₁ = j_r1 := by by_contra h0; exact hne1 (by rw [hR1]; simp [h0])
      subst hj1_eq
      have hCol_j1 : ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j₁) = if r = r₁ then V₁ p q else 0 := fun p q r => by
        by_cases hr : r = r₁
        · subst hr; simp [hR1]
        · simp [hr]; exact hColFill r₁ j₁ V₁ hV1U.1 (fun a b => by simp [hR1]) p q r hr
      let j₂ : BusLabel B := if j₁ = u then v else u
      have hj2_ne : j₂ ≠ j₁ := by rcases hj1_uv with rfl | rfl <;> simp [j₂, huv, huv.symm]
      have hNotJ2 : ∀ j : BusLabel B, j ≠ j₂ →
          ∃ (r_j : BusLabel B) (U_j : QMat), (U_jᴴ * U_j = 1 ∧ U_j * U_jᴴ = 1) ∧
            ∀ (p q : Qubit) (r : BusLabel B), H_O (p, r) (q, j) = if r = r_j then U_j p q else 0 := by
        intro j hj2
        by_cases hj1 : j = j₁
        · subst hj1; exact ⟨r₁, V₁, hV1U, hCol_j1⟩
        · have hju : j ≠ u := by rcases hj1_uv with rfl | rfl <;> simp [j₂, huv.symm] at hj2 <;> assumption
          have hjv : j ≠ v := by rcases hj1_uv with rfl | rfl <;> simp [j₂, huv.symm] at hj2 <;> assumption
          exact hColInact j hju hjv
      -- Complete the single remaining column `j₂`:
      let S_col : Finset (BusLabel B) := Finset.univ.erase j₂
      let f : BusLabel B → BusLabel B := fun j => if hj : j ≠ j₂ then Classical.choose (hNotJ2 j hj) else j₂
      have hf_inj : Set.InjOn f (S_col : Set (BusLabel B)) := by
        intro a₁ ha₁ a₂ ha₂ hEq
        by_contra hne12
        have h1 : a₁ ≠ j₂ := (Finset.mem_erase.mp ha₁).1
        have h2 : a₂ ≠ j₂ := (Finset.mem_erase.mp ha₂).1
        simp only [f, dif_pos h1, dif_pos h2] at hEq
        let U₁ := (Classical.choose_spec (hNotJ2 a₁ h1)).choose
        let U₂ := (Classical.choose_spec (hNotJ2 a₂ h2)).choose
        obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hNotJ2 a₁ h1)).choose_spec
        obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hNotJ2 a₂ h2)).choose_spec
        have hOrth : U₁ᴴ * U₂ = 0 := by
          ext p q
          have h0 := congrFun (congrFun hH_OU.1 (p, a₁)) (q, a₂)
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
            hne12, and_false, ↓reduceIte,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
          rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_eq_single (Classical.choose (hNotJ2 a₁ h1))]
          · rw [hG1 x p (Classical.choose (hNotJ2 a₁ h1)), hG2 x q (Classical.choose (hNotJ2 a₁ h1)),
              if_pos rfl, if_pos hEq]; rfl
          · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        have hOne : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
          calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
            _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
        rw [hOrth, Matrix.zero_mul] at hOne; exact zero_ne_one (congrFun (congrFun hOne 0) 0)
      have hImgCard : (S_col.image f).card = Fintype.card (BusLabel B) - 1 := by
        rw [Finset.card_image_of_injOn hf_inj, Finset.card_erase_of_mem (Finset.mem_univ j₂), Finset.card_univ]
      have hCard1 : (Finset.univ \ S_col.image f).card = 1 := by
        rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hImgCard]
        have hPos : 0 < Fintype.card (BusLabel B) := Fintype.card_pos_iff.mpr ⟨j₂⟩
        omega
      obtain ⟨r_last, hr_last⟩ := Finset.card_eq_one.mp hCard1
      have hColJ2_0 : ∀ (p q : Qubit) (r : BusLabel B), r ≠ r_last → H_O (p, r) (q, j₂) = 0 := by
        intro p q r hrl
        have hr_in : r ∈ S_col.image f := by
          by_contra h0
          have hm : r ∈ ({r_last} : Finset (BusLabel B)) := hr_last ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, h0⟩
          exact hrl (Finset.mem_singleton.mp hm)
        obtain ⟨j, hjS, hfj⟩ := Finset.mem_image.mp hr_in
        have hj2 : j ≠ j₂ := (Finset.mem_erase.mp hjS).1
        simp only [f, dif_pos hj2] at hfj
        let U_j := (Classical.choose_spec (hNotJ2 j hj2)).choose
        obtain ⟨hUjU, hGj⟩ := (Classical.choose_spec (hNotJ2 j hj2)).choose_spec
        exact hRowFill r j U_j hUjU.2 (fun a b => by rw [hGj a b r, if_pos hfj.symm]) p q j₂ hj2.symm
      let U_last : QMat := fun p q => H_O (p, r_last) (q, j₂)
      have hULastL : U_lastᴴ * U_last = 1 := by
        ext p q
        have h1 := congrFun (congrFun hH_OU.1 (p, j₂)) (q, j₂)
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
        rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single r_last]
        · rfl
        · intro r _ hr; simp [hColJ2_0 x p r hr]
        · intro hm; exact (hm (Finset.mem_univ r_last)).elim
      intro j
      by_cases hj : j = j₂
      · subst hj
        refine ⟨r_last, U_last, ⟨hULastL, mul_eq_one_comm.mp hULastL⟩, fun p q r => ?_⟩
        by_cases hr : r = r_last
        · subst hr; simp [U_last]
        · simp [hr, hColJ2_0 p q r hr]
      · exact hNotJ2 j hj
    · -- NO inactive row maps from `{u, v}` ⇒ by finite counting on inactive rows, `H_O` preserves `{u, v} ⊕ (M \ {u, v})`!
      push_neg at hExRowUV
      have hPres2 : ∀ (p q : Qubit) (r j : BusLabel B), (j = u ∨ j = v) → r ≠ u → r ≠ v → H_O (p, r) (q, j) = 0 :=
        fun p q r j hj hru hrv => hExRowUV r hru hrv p q j hj
      -- Show also `∀ (p q) (r j), (r = u ∨ r = v) → j ≠ u → j ≠ v → H_O (p, r) (q, j) = 0`!
      have hPres1 : ∀ (p q : Qubit) (r j : BusLabel B), (r = u ∨ r = v) → j ≠ u → j ≠ v → H_O (p, r) (q, j) = 0 := by
        let Inact : Finset (BusLabel B) := Finset.univ.filter fun i => i ≠ u ∧ i ≠ v
        have hRowIn : ∀ r ∈ Inact, ∃ j ∈ Inact, ∃ V : QMat, (Vᴴ * V = 1 ∧ V * Vᴴ = 1) ∧
            ∀ (p q : Qubit) (k : BusLabel B), H_O (p, r) (q, k) = if k = j then V p q else 0 := by
          intro r hr
          have ⟨hru, hrv⟩ := (Finset.mem_filter.mp hr).2
          obtain ⟨j_r, V_r, hVrU, hEq⟩ := hRowInact r hru hrv
          have hjr_in : j_r ∈ Inact := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
            · intro hju_eq
              subst j_r
              have hVne : ∃ p q : Qubit, V_r p q ≠ 0 := by
                by_contra h0; push_neg at h0
                have hZ : V_r = 0 := by ext p q; exact h0 p q
                rw [hZ, Matrix.zero_mul] at hVrU; exact zero_ne_one (congrFun (congrFun hVrU.2 0) 0)
              obtain ⟨p₀, q₀, hVpq⟩ := hVne
              have h0 := hPres2 p₀ q₀ r u (Or.inl rfl) hru hrv
              simp [hEq] at h0; exact hVpq h0
            · intro hjv_eq
              subst j_r
              have hVne : ∃ p q : Qubit, V_r p q ≠ 0 := by
                by_contra h0; push_neg at h0
                have hZ : V_r = 0 := by ext p q; exact h0 p q
                rw [hZ, Matrix.zero_mul] at hVrU; exact zero_ne_one (congrFun (congrFun hVrU.2 0) 0)
              obtain ⟨p₀, q₀, hVpq⟩ := hVne
              have h0 := hPres2 p₀ q₀ r v (Or.inr rfl) hru hrv
              simp [hEq] at h0; exact hVpq h0
          exact ⟨j_r, hjr_in, V_r, hVrU, hEq⟩
        let τ : BusLabel B → BusLabel B := fun r => if hr : r ∈ Inact then Classical.choose (hRowIn r hr) else r
        have hτ_inj : Set.InjOn τ (Inact : Set (BusLabel B)) := by
          intro r₁ hr₁ r₂ hr₂ hEq
          by_contra hne12
          have hr₁' : r₁ ∈ Inact := hr₁
          have hr₂' : r₂ ∈ Inact := hr₂
          simp only [τ, dif_pos hr₁', dif_pos hr₂'] at hEq
          obtain ⟨_, V₁, hV1U, hR1⟩ := Classical.choose_spec (hRowIn r₁ hr₁')
          obtain ⟨_, V₂, hV2U, hR2⟩ := Classical.choose_spec (hRowIn r₂ hr₂')
          have hOrth : V₁ * V₂ᴴ = 0 := by
            ext p q
            have h0 := congrFun (congrFun hH_OU.2 (p, r₁)) (q, r₂)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
              hne12, and_false, ↓reduceIte,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
            rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single (Classical.choose (hRowIn r₁ hr₁'))]
            · rw [hR1 p x (Classical.choose (hRowIn r₁ hr₁')), hR2 q x (Classical.choose (hRowIn r₁ hr₁')),
                if_pos rfl, if_pos hEq]; rfl
            · intro k _ hk; rw [hR1 p x k, if_neg hk, zero_mul]
            · intro hm; exact (hm (Finset.mem_univ _)).elim
          have hOne : (V₁ * V₂ᴴ) * (V₂ * V₁ᴴ) = 1 := by
            calc _ = V₁ * (V₂ᴴ * V₂) * V₁ᴴ := by simp [Matrix.mul_assoc]
              _ = 1 := by rw [hV2U.1, Matrix.mul_one, hV1U.2]
          rw [hOrth, Matrix.zero_mul] at hOne; exact zero_ne_one (congrFun (congrFun hOne 0) 0)
        have hτ_surj : Set.SurjOn τ (Inact : Set (BusLabel B)) (Inact : Set (BusLabel B)) :=
          Finset.surjOn_of_injOn_of_card_le τ
            (fun r hr => by
              have hr' : r ∈ Inact := hr
              simp only [τ, dif_pos hr']
              exact (Classical.choose_spec (hRowIn r hr')).1)
            hτ_inj le_rfl
        intro p q r j hr hju hjv
        have hj_in : j ∈ Inact := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hju, hjv⟩
        obtain ⟨r₀, hr₀, hτr0⟩ := hτ_surj hj_in
        have hr₀' : r₀ ∈ Inact := hr₀
        have ⟨hr0u, hr0v⟩ := (Finset.mem_filter.mp hr₀').2
        have hrr0 : r ≠ r₀ := by rcases hr with rfl | rfl <;> exact Ne.symm ‹_›
        have hτr0' : Classical.choose (hRowIn r₀ hr₀') = j := by simpa [τ, dif_pos hr₀'] using hτr0
        obtain ⟨_, V₀, hV0U, hR0⟩ := Classical.choose_spec (hRowIn r₀ hr₀')
        exact hColFill r₀ j V₀ hV0U.1 (fun a b => by rw [hR0 a b j, if_pos hτr0'.symm]) p q r hrr0
      have hPresUV : ∀ (p q : Qubit) (r j : BusLabel B),
          ((r = u ∨ r = v) ∧ j ≠ u ∧ j ≠ v ∨ (j = u ∨ j = v) ∧ r ≠ u ∧ r ≠ v) → H_O (p, r) (q, j) = 0 := by
        intro p q r j hC
        rcases hC with ⟨hr, hju, hjv⟩ | ⟨hj, hru, hrv⟩
        · exact hPres1 p q r j hr hju hjv
        · exact hPres2 p q r j hj hru hrv
      have hMonoUV := siteB_blockUV_mono_O ctx hFullA hFullB H hH hd hne hKern u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
        g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀_unit hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h hh hhH hPresUV
      intro j
      by_cases hju : j = u
      · subst j
        rcases hMonoUV with hA0 | hA1
        · -- `H_O (_, u) (_, u) = 0` ⇒ column `u` is supported ONLY on row `v`!
          let B₀ : QMat := fun p q => H_O (p, v) (q, u)
          have hB0L : B₀ᴴ * B₀ = 1 := by
            ext p q
            have h1 := congrFun (congrFun hH_OU.1 (p, u)) (q, u)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
            rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single v]
            · rfl
            · intro r _ hr
              by_cases hru : r = u
              · subst r; have h0 := congrFun (congrFun hA0 x) p; dsimp only [H_O, O]; simp [h0]
              · simp [hPres2 x p r u (Or.inl rfl) hru hr]
            · intro hm; exact (hm (Finset.mem_univ v)).elim
          refine ⟨v, B₀, ⟨hB0L, mul_eq_one_comm.mp hB0L⟩, fun p q r => ?_⟩
          by_cases hrv : r = v
          · subst r; simp [B₀]
          · simp only [hrv, ↓reduceIte]
            by_cases hru : r = u
            · subst r; exact congrFun (congrFun hA0 p) q
            · exact hPres2 p q r u (Or.inl rfl) hru hrv
        · -- `H_O (_, u) (_, v) = 0` ⇒ row `u` is supported ONLY on column `u` (unitary `A₀`) ⇒ column `u` is supported ONLY on row `u`!
          let A₀ : QMat := fun p q => H_O (p, u) (q, u)
          have hA0R : A₀ * A₀ᴴ = 1 := by
            ext p q
            have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
            simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
              Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
            rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
            refine Finset.sum_congr rfl fun x _ => ?_
            rw [Finset.sum_eq_single u]
            · rfl
            · intro k _ hk
              by_cases hkv : k = v
              · subst k; have h0 := congrFun (congrFun hA1 p) x; dsimp only [H_O, O]; simp [h0]
              · simp [hPres1 p x u k (Or.inl rfl) hk hkv]
            · intro hm; exact (hm (Finset.mem_univ u)).elim
          have hA0L : A₀ᴴ * A₀ = 1 := mul_eq_one_comm.mp hA0R
          refine ⟨u, A₀, ⟨hA0L, hA0R⟩, fun p q r => ?_⟩
          by_cases hru : r = u
          · subst r; simp [A₀]
          · simp [hru]; exact hColFill u u A₀ hA0L (fun a b => rfl) p q r hru
      · by_cases hjv : j = v
        · subst j
          rcases hMonoUV with hA0 | hA1
          · -- `H_O (_, u) (_, u) = 0` ⇒ row `u` is supported ONLY on column `v` (unitary `A₁`) ⇒ column `v` is supported ONLY on row `u`!
            let A₁ : QMat := fun p q => H_O (p, u) (q, v)
            have hA1R : A₁ * A₁ᴴ = 1 := by
              ext p q
              have h1 := congrFun (congrFun hH_OU.2 (p, u)) (q, u)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
              rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single v]
              · rfl
              · intro k _ hk
                by_cases hku : k = u
                · subst k; have h0 := congrFun (congrFun hA0 p) x; dsimp only [H_O, O]; simp [h0]
                · simp [hPres1 p x u k (Or.inl rfl) hku hk]
              · intro hm; exact (hm (Finset.mem_univ v)).elim
            have hA1L : A₁ᴴ * A₁ = 1 := mul_eq_one_comm.mp hA1R
            refine ⟨u, A₁, ⟨hA1L, hA1R⟩, fun p q r => ?_⟩
            by_cases hru : r = u
            · subst r; simp [A₁]
            · simp [hru]; exact hColFill u v A₁ hA1L (fun a b => rfl) p q r hru
          · -- `H_O (_, u) (_, v) = 0` ⇒ column `v` is supported ONLY on row `v`!
            let B₁ : QMat := fun p q => H_O (p, v) (q, v)
            have hB1L : B₁ᴴ * B₁ = 1 := by
              ext p q
              have h1 := congrFun (congrFun hH_OU.1 (p, v)) (q, v)
              simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq, and_true,
                Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h1
              rw [Matrix.mul_apply, Matrix.one_apply, ← h1]
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [Finset.sum_eq_single v]
              · rfl
              · intro r _ hr
                by_cases hru : r = u
                · subst r; have h0 := congrFun (congrFun hA1 x) p; dsimp only [H_O, O]; simp [h0]
                · simp [hPres2 x p r v (Or.inr rfl) hru hr]
              · intro hm; exact (hm (Finset.mem_univ v)).elim
            refine ⟨v, B₁, ⟨hB1L, mul_eq_one_comm.mp hB1L⟩, fun p q r => ?_⟩
            by_cases hrv : r = v
            · subst r; simp [B₁]
            · simp only [hrv, ↓reduceIte]
              by_cases hru : r = u
              · subst r; exact congrFun (congrFun hA1 p) q
              · exact hPres2 p q r v (Or.inr rfl) hru hrv
        · exact hColInact j hju hjv
  -- Extract permutation `σ : Equiv.Perm (BusLabel B)` from `hAllCols`!
  let σ_fn : BusLabel B → BusLabel B := fun j => Classical.choose (hAllCols j)
  have hσ_inj : Function.Injective σ_fn := by
    intro j₁ j₂ hEq
    by_contra hne12
    let U₁ := (Classical.choose_spec (hAllCols j₁)).choose
    let U₂ := (Classical.choose_spec (hAllCols j₂)).choose
    obtain ⟨hU1U, hG1⟩ := (Classical.choose_spec (hAllCols j₁)).choose_spec
    obtain ⟨hU2U, hG2⟩ := (Classical.choose_spec (hAllCols j₂)).choose_spec
    have hOrth : U₁ᴴ * U₂ = 0 := by
      ext p q
      have h0 := congrFun (congrFun hH_OU.1 (p, j₁)) (q, j₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Prod.mk.injEq,
        hne12, and_false, ↓reduceIte,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)] at h0
      rw [Matrix.mul_apply, Matrix.zero_apply, ← h0]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_eq_single (Classical.choose (hAllCols j₁))]
      · rw [hG1 x p (Classical.choose (hAllCols j₁)), hG2 x q (Classical.choose (hAllCols j₁)),
          if_pos rfl, if_pos hEq]; rfl
      · intro r _ hr; rw [hG1 x p r, if_neg hr, star_zero, zero_mul]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    have hOne : (U₁ᴴ * U₂) * (U₂ᴴ * U₁) = 1 := by
      calc _ = U₁ᴴ * (U₂ * U₂ᴴ) * U₁ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hU2U.2, Matrix.mul_one, hU1U.1]
    rw [hOrth, Matrix.zero_mul] at hOne; exact zero_ne_one (congrFun (congrFun hOne 0) 0)
  let σ : Equiv.Perm (BusLabel B) := Equiv.ofBijective σ_fn (Finite.injective_iff_bijective.mp hσ_inj)
  exact ⟨σ, fun j => (Classical.choose_spec (hAllCols j)).choose, fun p q r j =>
    (Classical.choose_spec (hAllCols j)).choose_spec.2 p q r⟩

/-- **BRANCH B COMPLETE (`IsSingleEdge H → PPT` on `NOCROSS_C1_OPRANK4_V2`):**
When `HasRawSliceRank4A ∧ HasRawSliceRank4B`, `H` has no cross-order entries, `ctx.T = localCircuit wordLetters`
with every letter and its adjoint in `ctx.G`, and `IsSingleEdge H`, then for EVERY mediator density `ρ`,
the terminal matter state `terminalMatter ctx ρ.matrix` is PPT! -/
theorem branchB_ppt (ctx : QuantumContext B)
    (hR4A : HasRawSliceRank4A ctx.ω.matrix) (hR4B : HasRawSliceRank4B ctx.ω.matrix)
    (wordLetters : List (LocalLetter B))
    (hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G)
    (hCirc : localCircuit wordLetters = ctx.T)
    (H : BusMat B) (hH : H.IsHermitian) (hd : ∀ i, H i i = 0) (hne : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (hNoCross : ∀ i j : BusLabel B, i.1 ≠ j.1 → H i j = 0)
    (hSE_ex : IsSingleEdge H) (ρ : Density (BusLabel B)) :
    (Classification.partialTranspose (terminalMatter ctx ρ.matrix)).PosSemidef := by
  have hFullA := hasFullAliceSliceSpan_of_rawSliceRank4A hR4A
  have hFullB := hasFullBobSliceSpan_of_rawSliceRank4B hR4B
  obtain ⟨u, v, huv, hSE⟩ := hSE_ex
  have hHuv : H u v ≠ 0 := by
    by_contra h0
    have hHvu : H v u = 0 := by
      have hS : H v u = star (H u v) := by
        simpa [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq v) u).symm
      rw [hS, h0, star_zero]
    apply hne; ext i j
    by_contra hne0
    rcases hSE i j hne0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hne0 h0
    · exact hne0 hHvu
  -- Helper: given a `.siteA` anchor `g₀` mapping inactive `a₀ ∉ {u, v}` into `{u, v}`, prove PPT directly!
  have hAnchorA : ∀ (ctx' : QuantumContext B),
      HasFullAliceSliceSpan ctx'.ω.matrix → HasFullBobSliceSpan ctx'.ω.matrix →
      ∀ (wl : List (LocalLetter B)),
        (∀ l ∈ wl, l.toMatrix ∈ ctx'.G ∧ l.toMatrixᴴ ∈ ctx'.G) →
        localCircuit wl = ctx'.T →
        (∀ X, InQuantumShadowKernel ctx'.ω.matrix ctx'.T X ↔ (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        ∀ (g₀ : SiteGate B) (a₀ r₀ : BusLabel B) (p₀ q₀ : Qubit),
          localLiftA g₀ ∈ ctx'.G → (localLiftA g₀)ᴴ ∈ ctx'.G →
          (r₀ = u ∨ r₀ = v) → a₀ ≠ u → a₀ ≠ v → g₀ (p₀, r₀) (q₀, a₀) ≠ 0 →
          (Classification.partialTranspose (terminalMatter ctx' ρ.matrix)).PosSemidef := by
    intro ctx' hFA hFB wl hMem hC hK g₀ a₀ r₀ p₀ q₀ hg₀ hg₀H hr₀ ha₀u ha₀v hne0
    have hInact_a0 : ∀ b : BusLabel B, H a₀ b = 0 := fun b => by
      by_contra h0; rcases hSE a₀ b h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
      · exact ha₀u rfl
      · exact ha₀v rfl
    obtain ⟨w₀, W₀, hw₀U, hW₀L, hg₀_col, hClique⟩ :=
      HeadlineShadowGQuantumB2NativeR2NoCrossCell1Close.ctx_fullSliceA_inactive_product_and_clique ctx' hFA H hH hK g₀ hg₀ hg₀H a₀ hInact_a0
    have hw₀_r0 : w₀ r₀ ≠ 0 := by
      intro h0; apply hne0; rw [hg₀_col, h0, zero_mul]
    have hw₀_supp : ∀ k : BusLabel B, k ≠ u → k ≠ v → w₀ k = 0 := fun k hku hkv => by
      have hkr0 : k ≠ r₀ := by rcases hr₀ with rfl | rfl <;> assumption
      have hHkr0 : H k r₀ = 0 := by
        by_contra h0; rcases hSE k r₀ h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact hku rfl
        · exact hkv rfl
      rcases hClique k r₀ hkr0 hHkr0 with h1 | h2
      · exact h1
      · exact (hw₀_r0 h2).elim
    let O := singleEdgeBasisO u v w₀
    have ⟨hOL, hOR⟩ := singleEdgeBasisO_unitary u v huv w₀ hw₀U hw₀_supp
    -- Apply `siteA_isBusMonomialInBasis_O` to `g₀` itself to extract `c₁ ≠ a₀` and `W₁`!
    obtain ⟨σ₀, U₀_fn, hU₀U, hg₀_mono⟩ :=
      siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE g₀ hg₀ hg₀H
        w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g₀ hg₀ hg₀H
    -- Check `σ₀ a₀ = u`:
    have hσ0_a0 : σ₀ a₀ = u := by
      have hW0_ne : ∃ p q : Qubit, W₀ p q ≠ 0 := by
        by_contra h0; push_neg at h0
        have hZ : W₀ = 0 := by ext p q; exact h0 p q
        rw [hZ, Matrix.mul_zero] at hW₀L; exact zero_ne_one (congrFun (congrFun hW₀L 0) 0)
      obtain ⟨p, q, hWpq⟩ := hW0_ne
      have hVal : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) = W₀ p q := by
        have h1 : (((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)) (p, u) (q, a₀) =
            (((1 : QMat) ⊗ₖ Oᴴ) * g₀) (p, u) (q, a₀) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
          rw [Finset.sum_eq_single q]
          · rw [Finset.sum_eq_single a₀]
            · simp [O, singleEdgeBasisO, ha₀u, ha₀v]
            · intro k _ hk; simp [O, singleEdgeBasisO, ha₀u, ha₀v, hk]
            · intro hm; exact (hm (Finset.mem_univ a₀)).elim
          · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [hx]
          · intro hm; exact (hm (Finset.mem_univ q)).elim
        rw [h1]
        simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
        rw [Finset.sum_eq_single p]
        · simp only [↓reduceIte, one_mul, hg₀_col, O, singleEdgeBasisO]
          trans (∑ s : BusLabel B, star (w₀ s) * w₀ s) * W₀ p q
          · rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s _ => by ring
          · have h1' : ∑ s : BusLabel B, star (w₀ s) * w₀ s = 1 := by simpa [dotProduct, Pi.star_apply] using hw₀U
            rw [h1', one_mul]
        · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
        · intro hm; exact (hm (Finset.mem_univ p)).elim
      have h2 := hg₀_mono p q u a₀
      rw [hVal] at h2
      by_contra hne_u
      have hne_u' : u ≠ σ₀ a₀ := fun h => hne_u h.symm
      simp [hne_u'] at h2; exact hWpq h2
    let c₁ : BusLabel B := σ₀.symm v
    have hc₁a₀ : c₁ ≠ a₀ := by
      rintro h; apply huv
      calc u = σ₀ a₀ := hσ0_a0.symm
        _ = σ₀ c₁ := by rw [h]
        _ = v := σ₀.apply_symm_apply v
    let W₁ : QMat := U₀_fn c₁
    have hW₁L : W₁ᴴ * W₁ = 1 := (hU₀U c₁).1
    have hg₀_c1 : ∀ (p q : Qubit) (r : BusLabel B),
        (g₀ * ((1 : QMat) ⊗ₖ O)) (p, r) (q, c₁) = O r v * W₁ p q := fun p q r => by
      have hOR' : ((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ) = 1 := by
        rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hOR, Matrix.one_kronecker_one]
      let G₀_O : SiteGate B := ((1 : QMat) ⊗ₖ Oᴴ) * g₀ * ((1 : QMat) ⊗ₖ O)
      have hAssoc : g₀ * ((1 : QMat) ⊗ₖ O) = ((1 : QMat) ⊗ₖ O) * G₀_O := by
        calc _ = (((1 : QMat) ⊗ₖ O) * ((1 : QMat) ⊗ₖ Oᴴ)) * (g₀ * ((1 : QMat) ⊗ₖ O)) := by rw [hOR', Matrix.one_mul]
          _ = _ := by simp [G₀_O, Matrix.mul_assoc]
      rw [hAssoc]
      simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
      rw [Finset.sum_eq_single p]
      · simp only [↓reduceIte, one_mul]
        rw [Finset.sum_eq_single v]
        · dsimp only [G₀_O, O]; rw [hg₀_mono p q v c₁]; simp [c₁, W₁]
        · intro s _ hs; dsimp only [G₀_O, O]; rw [hg₀_mono p q s c₁]; simp [c₁, hs]
        · intro hm; exact (hm (Finset.mem_univ v)).elim
      · intro x _ hx; refine Finset.sum_eq_zero fun s _ => by simp [Ne.symm hx]
      · intro hm; exact (hm (Finset.mem_univ p)).elim
    -- Now EVERY letter `l ∈ wl` satisfies `IsBusMonomialInBasis O l.toMatrix`!
    have hAllMono : ∀ l ∈ wl, IsBusMonomialInBasis O l.toMatrix := by
      intro l hl
      cases l with
      | siteA g =>
        obtain ⟨σ, U_fn, _, hEq⟩ := siteA_isBusMonomialInBasis_O ctx' hFA H hH hK u v a₀ huv ha₀u ha₀v hSE
          g₀ hg₀ hg₀H w₀ W₀ hw₀U hw₀_supp hW₀L hg₀_col g (hMem _ hl).1 (hMem _ hl).2
        refine ⟨σ, U_fn, fun _ => 1, fun a₁ b₁ a₂ b₂ r j => ?_⟩
        have hMat : (((1 : CMatrix Path Path) ⊗ₖ Oᴴ) * localLiftA g * ((1 : CMatrix Path Path) ⊗ₖ O))
            ((a₁, b₁), r) ((a₂, b₂), j) =
            (if b₁ = b₂ then 1 else 0) * (((1 : QMat) ⊗ₖ Oᴴ) * g * ((1 : QMat) ⊗ₖ O)) (a₁, r) (a₂, j) := by
          simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Matrix.conjTranspose_apply,
            HeadlineShadowGQFTExclusion.localLiftA_apply, Prod.mk.injEq,
            Fintype.sum_prod_type (α₁ := Path) (α₂ := BusLabel B),
            Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
          have hS1 : ∀ (y₁ y₂ : Qubit) (l : BusLabel B),
              (∑ x₁ : Qubit, ∑ x₂ : Qubit, ∑ k : BusLabel B,
                ((if a₁ = x₁ ∧ b₁ = x₂ then (1 : ℂ) else 0) * star (O k r)) *
                  ((if x₂ = y₂ then (1 : ℂ) else 0) * g (x₁, k) (y₁, l))) =
              if b₁ = y₂ then ∑ k : BusLabel B, star (O k r) * g (a₁, k) (y₁, l) else 0 := by
            intro y₁ y₂ l
            rw [Finset.sum_eq_single a₁]
            · rw [Finset.sum_eq_single b₁]
              · by_cases hb : b₁ = y₂ <;> simp [hb]
              · intro x₂ _ hx2; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx2]
              · intro hm; exact (hm (Finset.mem_univ b₁)).elim
            · intro x₁ _ hx1; refine Finset.sum_eq_zero fun x₂ _ => Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx1]
            · intro hm; exact (hm (Finset.mem_univ a₁)).elim
          simp_rw [hS1]
          rw [Finset.sum_eq_single a₂]
          · rw [Finset.sum_eq_single b₂]
            · by_cases hb : b₁ = b₂
              · subst hb
                simp only [↓reduceIte, one_mul, and_self, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := BusLabel B)]
                symm
                rw [Finset.sum_eq_single a₂]
                · refine Finset.sum_congr rfl fun l _ => ?_
                  simp only [↓reduceIte, one_mul]; congr 1
                  rw [Finset.sum_eq_single a₁]
                  · simp
                  · intro x _ hx; refine Finset.sum_eq_zero fun k _ => by simp [Ne.symm hx]
                  · intro hm; exact (hm (Finset.mem_univ a₁)).elim
                · intro y _ hy; refine Finset.sum_eq_zero fun l _ => by simp [hy]
                · intro hm; exact (hm (Finset.mem_univ a₂)).elim
              · simp [hb]
            · intro y₂ _ hy2; refine Finset.sum_eq_zero fun l _ => by simp [hy2]
            · intro hm; exact (hm (Finset.mem_univ b₂)).elim
          · intro y₁ _ hy1; refine Finset.sum_eq_zero fun y₂ _ => Finset.sum_eq_zero fun l _ => by simp [hy1]
          · intro hm; exact (hm (Finset.mem_univ a₂)).elim
        dsimp only [LocalLetter.toMatrix]
        rw [hMat, hEq]
        by_cases hr : r = σ j <;> simp [hr, Matrix.one_apply, mul_comm]
      | siteB h =>
        exact siteB_isBusMonomialInBasis_O ctx' hFA hFB H hH hd hne hK u v a₀ c₁ huv ha₀u ha₀v hc₁a₀ hSE
          g₀ hg₀ hg₀H w₀ W₀ W₁ hw₀U hw₀_supp hW₀L hW₁L hg₀_col hg₀_c1 h (hMem _ hl).1 (hMem _ hl).2
    have hTMono : IsBusMonomialInBasis O ctx'.T := hC ▸ isBusMonomialInBasis_localCircuit O hOL hOR wl hAllMono
    exact ppt_of_isBusMonomialInBasis ctx' O hOL hOR hTMono ρ
  -- Split on Subbranch B1 vs Subbranch B2!
  by_cases hExInact : ∃ l ∈ wordLetters, ∃ (x y : Path) (r a : BusLabel B),
      (r = u ∨ r = v) ∧ a ≠ u ∧ a ≠ v ∧ l.toMatrix (x, r) (y, a) ≠ 0
  · obtain ⟨l₀, hl₀, ⟨a₁, b₁⟩, ⟨a₂, b₂⟩, r₀, a₀, hr₀, ha₀u, ha₀v, hne0⟩ := hExInact
    cases l₀ with
    | siteA g₀ =>
      have hg₀_ne : g₀ (a₁, r₀) (a₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftA_apply, h0]
      exact hAnchorA ctx hFullA hFullB wordLetters hLettersMem hCirc hKern
        g₀ a₀ r₀ a₁ a₂ (hLettersMem _ hl₀).1 (hLettersMem _ hl₀).2 hr₀ ha₀u ha₀v hg₀_ne
    | siteB h₀ =>
      have hh₀_ne : h₀ (b₁, r₀) (b₂, a₀) ≠ 0 := by
        intro h0; apply hne0; simp [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_apply, h0]
      -- Swap `wordLetters` (`.siteA ↔ .siteB`) and apply `hAnchorA` to `ctx.swap`!
      let swapLetter : LocalLetter B → LocalLetter B
        | .siteA g => .siteB g
        | .siteB h => .siteA h
      have hSwapLetterMat : ∀ l : LocalLetter B, (swapLetter l).toMatrix = swapWholeMatrix l.toMatrix := fun l => by
        cases l with
        | siteA g =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
        | siteB h =>
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
          simp [swapLetter, LocalLetter.toMatrix, swapWholeMatrix, swapWholeEquiv,
            HeadlineShadowGQFTExclusion.localLiftA_apply, HeadlineShadowGQFTExclusion.localLiftB_apply]
      let wlSw : List (LocalLetter B) := wordLetters.map swapLetter
      have hCircSw : localCircuit wlSw = ctx.swap.T := by
        have hInd : ∀ w : List (LocalLetter B), localCircuit (w.map swapLetter) = swapWholeMatrix (localCircuit w) := by
          intro w; induction w with
          | nil =>
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩
            simp [localCircuit, swapWholeMatrix, swapWholeEquiv, Matrix.one_apply, Prod.mk.injEq, and_comm]
          | cons l tl ih =>
            have h1 : localCircuit ((l :: tl).map swapLetter) = localCircuit (tl.map swapLetter) * (swapLetter l).toMatrix := rfl
            have h2 : localCircuit (l :: tl) = localCircuit tl * l.toMatrix := rfl
            rw [h1, ih, hSwapLetterMat, ← swapWholeMatrix_mul, ← h2]
        rw [hInd wordLetters, hCirc]; rfl
      have hMemSw : ∀ l ∈ wlSw, l.toMatrix ∈ ctx.swap.G ∧ l.toMatrixᴴ ∈ ctx.swap.G := by
        intro l hl
        obtain ⟨l', hl', rfl⟩ := List.mem_map.mp hl
        have hInv : swapWholeMatrix (swapWholeMatrix l'.toMatrix) = l'.toMatrix := by
          ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩; rfl
        constructor
        · change swapWholeMatrix (swapLetter l').toMatrix ∈ ctx.G
          rw [hSwapLetterMat, hInv]; exact (hLettersMem l' hl').1
        · change swapWholeMatrix ((swapLetter l').toMatrixᴴ) ∈ ctx.G
          have hInv' : swapWholeMatrix (swapWholeMatrix l'.toMatrixᴴ) = l'.toMatrixᴴ := by
            ext ⟨⟨p₁, q₁⟩, m₁⟩ ⟨⟨p₂, q₂⟩, m₂⟩; rfl
          rw [hSwapLetterMat, ← swapWholeMatrix_conjTranspose, hInv']; exact (hLettersMem l' hl').2
      have hFullSwA : HasFullAliceSliceSpan ctx.swap.ω.matrix := ctx_swap_fullAliceSpan ctx hFullB
      have hFullSwB : HasFullBobSliceSpan ctx.swap.ω.matrix := by
        intro M; obtain ⟨c, hc⟩ := hFullA M; refine ⟨c, ?_⟩; rw [hc]
        ext a₁ a₂; simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun p _ => rfl
      have hKernSw := ctx_swap_kern ctx H hKern
      have hh₀Sw : localLiftA h₀ ∈ ctx.swap.G := ctx_swap_liftA_mem ctx h₀ (hLettersMem _ hl₀).1
      have hh₀HSw : (localLiftA h₀)ᴴ ∈ ctx.swap.G := by
        rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        have h1 : localLiftB h₀ᴴ ∈ ctx.G := by
          simpa [LocalLetter.toMatrix, HeadlineShadowGQFTExclusion.localLiftB_conjTranspose] using (hLettersMem _ hl₀).2
        exact ctx_swap_liftA_mem ctx h₀ᴴ h1
      exact ppt_of_swap_ppt ctx ρ (hAnchorA ctx.swap hFullSwA hFullSwB wlSw hMemSw hCircSw hKernSw
        h₀ a₀ r₀ b₁ b₂ hh₀Sw hh₀HSw hr₀ ha₀u ha₀v hh₀_ne)
  · push_neg at hExInact
    exact (branchB1_false ctx hFullA hFullB wordLetters hLettersMem hCirc H hH hd hne hKern hNoCross
      u v huv hHuv hSE hExInact).elim

end BranchB

end NoCrossOpRank4Close

/-! ## Section 5: Top-Level Exports (`nocross_cell1_oprank4_close` & `nocross_1cell_remaining`) -/

/-- **WHOLE-CELL CLOSURE OF `NOCROSS_C1_OPRANK4_V2` (`IGGI_NOCROSS_OPRANK_2CELL_V2`, ZERO UNPAID CALLBACKS):**
Discharges 100% of the exact `hC1` callback of frozen `SixBirdsQGGR.Verdict.nocross_oprank_2cell_partition`
(`HasRawSliceRank4A ctx.ω.matrix ∧ HasRawSliceRank4B ctx.ω.matrix`) by combining:
- **Branch A (`¬ IsSingleEdge H`):** `NoCrossOpRank4Close.branchA_false` (`False`), and
- **Branch B (`IsSingleEdge H`):** `NoCrossOpRank4Close.branchB_ppt` + `not_gie_of_ppt m`. -/
theorem nocross_cell1_oprank4_close
    (m : ConcreteSemantics.Model)
    (rest : ℕ) (hrest : 0 < rest)
    (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest)
    (_hOrder : m.core.order = .shared rest e) :
    letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
    ∀ (ctx : QuantumContext (Fin rest))
      (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
      (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
      (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ) (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
      ctx.ω = m.point.matter →
      (∀ c : Fin m.core.primitiveCount,
        (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
      wordLetters = m.core.word.map primitiveLetters →
      temporalLetters = m.temporalWord.map primitiveLetters →
      localCircuit wordLetters = ctx.T →
      localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
      ctx.T = reindexedCircuit m e m.core.word →
      (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
      K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
      reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
        (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
      H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
      (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
        (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
      (∀ i j, i.1 ≠ j.1 → H i j = 0) →
      (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
        terminalMatter ctx (m.point.mediator.reindex e).matrix →
      ¬ ((∀ l ∈ wordLetters, ∃ U : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteA U) ∨
         (∀ l ∈ wordLetters, ∃ V : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteB V)) →
      NoCrossCell_OpRank4_V2 ctx →
      ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
  intro ctx primitiveLetters wordLetters _temporalLetters _K _f H
    _hω hPrim hWmap _hTmap hCirc _hTempCirc _hT _hf _hOpp _hK _hComm _hSq _hCompare
    hH hd hne hKern hNoCross _hSplit hOut _hOne hR4
  have hLettersMem : ∀ l ∈ wordLetters, l.toMatrix ∈ ctx.G ∧ l.toMatrixᴴ ∈ ctx.G := by
    intro l hl
    rw [hWmap] at hl
    obtain ⟨c, _, rfl⟩ := List.mem_map.mp hl
    exact hPrim c
  by_cases hSE : NoCrossOpRank4Close.IsSingleEdge H
  · apply not_gie_of_ppt m
    rw [hOut]
    exact NoCrossOpRank4Close.branchB_ppt ctx hR4.1 hR4.2 wordLetters hLettersMem hCirc
      H hH hd hne hKern hNoCross hSE (m.point.mediator.reindex e)
  · exact (NoCrossOpRank4Close.branchA_false ctx hR4.1 hR4.2 wordLetters hLettersMem hCirc
      H hH hd hne hKern hNoCross hSE).elim

/-- **1-CELL REMAINING PARTITION RETURN (`2 -> 1` OPEN CELLS ON `IGGI_NOCROSS_OPRANK_2CELL_V2`):**
Wires `nocross_cell1_oprank4_close` directly into frozen `SixBirdsQGGR.Verdict.nocross_oprank_2cell_partition`,
leaving ONLY `NOCROSS_C2_OPRANK_LE3_V2` (`hC2`) unpaid! -/
theorem nocross_1cell_remaining
    (kappa : Comparator) (m : ConcreteSemantics.Model)
    (hB : m ∈ ConcreteSemantics.B (OriginalDisjointControl.row kappa))
    (hG : ShadowGPredicate m) (hBg : m.core.background = .quantum)
    (hNoCrossModel : ModelHasZeroCrossOrderPopEffect m)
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
    (hC2 : ∀ (rest : ℕ) (hrest : 0 < rest)
      (e : Fin m.core.mediatorSize ≃ Qubit × Fin rest),
      m.core.order = .shared rest e →
      letI : Nonempty (Fin rest) := shared_nonempty_fin hrest
      ∀ (ctx : QuantumContext (Fin rest))
        (primitiveLetters : Fin m.core.primitiveCount → LocalLetter (Fin rest))
        (wordLetters temporalLetters : List (LocalLetter (Fin rest)))
        (K : CMatrix Path Path) (f : Qubit × Fin rest → ℂ) (H : CMatrix (Qubit × Fin rest) (Qubit × Fin rest)),
        ctx.ω = m.point.matter →
        (∀ c : Fin m.core.primitiveCount,
          (primitiveLetters c).toMatrix ∈ ctx.G ∧ (primitiveLetters c).toMatrixᴴ ∈ ctx.G) →
        wordLetters = m.core.word.map primitiveLetters →
        temporalLetters = m.temporalWord.map primitiveLetters →
        localCircuit wordLetters = ctx.T →
        localCircuit temporalLetters = sharedTemporalOp ctx.LA ctx.LB →
        ctx.T = reindexedCircuit m e m.core.word →
        (∀ i, f i = 1 ∨ f i = -1) → (∀ b, f (0, b) = -f (1, b)) →
        K.IsHermitian → Commute K ctx.ω.matrix → K * K * ctx.ω.matrix = ctx.ω.matrix →
        reachedOrderReflection ctx * (ctx.ω.matrix ⊗ₖ (1 : CMatrix (Qubit × Fin rest) (Qubit × Fin rest))) =
          (K * ctx.ω.matrix) ⊗ₖ Matrix.diagonal f →
        H.IsHermitian → (∀ i, H i i = 0) → H ≠ 0 →
        (∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
          (∀ i, X i i = 0) ∧ (H * X).trace = 0) →
        (∀ i j, i.1 ≠ j.1 → H i j = 0) →
        (3 ≤ rest ∧ (∃ b₀ : Fin rest, f (0, b₀) = 1) ∧ (∃ b₁ : Fin rest, f (0, b₁) = -1)) →
        (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix =
          terminalMatter ctx (m.point.mediator.reindex e).matrix →
        ¬ ((∀ l ∈ wordLetters, ∃ U : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteA U) ∨
           (∀ l ∈ wordLetters, ∃ V : CMatrix (Qubit × Qubit × Fin rest) (Qubit × Qubit × Fin rest), l = .siteB V)) →
        NoCrossCell_OpRankLe3_V2 ctx →
        ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) :=
  nocross_oprank_2cell_partition kappa m hB hG hBg hNoCrossModel hStrictExtracted
    (fun rest hrest e hOrder => nocross_cell1_oprank4_close m rest hrest e hOrder)
    hC2

end SixBirdsQGGR.Verdict
