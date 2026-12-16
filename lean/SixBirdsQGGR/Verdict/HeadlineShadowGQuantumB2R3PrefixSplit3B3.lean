import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Defect3B3

/-! # Execution-Prefix Split-Resolution Laws for 3B-III (`L2`, `L3`, `L3-MAT`)

This module mechanizes the exact algebraic laws governing left multiplication of
an arbitrary circuit matrix `W` by a legal `IsR3SplitOrLocal` letter:

- **Prefix membership (`prefix_mem_G_of_3B3`, `terminal_mul_prefix_mem_G_of_3B3`):**
  Every execution prefix `Π_t = localCircuit (w.take t)` and every product
  `ctx.T * Π_t` lies in `ctx.G`.
- **Law L2 (`compressedEffect_left_monomial_row`, `compressedEffect_left_busMonomial`,
  `compressedEffect_left_splitOrLocalA_nonsplit`, `compressedEffect_left_splitOrLocalB_nonsplit`):**
  Left multiplication by any bus-monomial row (and in particular by any non-split
  label `u ∉ Splus` of `IsR3SplitOrLocal`) preserves `compressedEffect` identically
  up to output label relabeling.
- **Law L3 (`compressedEffect_left_splitA_slice`, `compressedEffect_left_splitA_sum`,
  `compressedEffect_left_splitB_slice`, `compressedEffect_left_splitB_sum`):**
  At any split pair `(u, j) ↦ (m0, m1)` of `IsR3SplitOrLocal`, the population at `m_a`
  equals the site-resolved sum of the `a`-th site slices of `u` and `j`, with zero
  `(u, j)` cross-term, and their sum preserves `D_u + D_j`.
- **Law L3-MAT (`matterBlock_splitA_sum_diag_u`, `matterBlock_splitA_sum_diag_j`,
  `matterBlock_splitA_sum_offdiag`, and Bob counterparts):**
  For `matterBlock ω W m r s := columnBlock W m r * ω * (columnBlock W m s)ᴴ`,
  the phase-opposition condition `star ψ1 * φ1 = -(star ψ0 * φ0)` makes the
  off-diagonal site block `(cu, 1 - cu)` of `M_{m0}(gW) + M_{m1}(gW)` equal the
  `Z_site`-twisted cross-term `(φ0 * star ψ0) * (⟨0|_site A ω Bᴴ |0⟩ - ⟨1|_site A ω Bᴴ |1⟩)`.
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix Kronecker Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixSplit3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQFTExclusion HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Full
open HeadlineShadowGQuantumB2R3Uncond (columnBlock)
open HeadlineShadowGQuantumB2R3Finish3B3
open HeadlineShadowGQuantumB2R3Defect3B3

open private clock_block_mul from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3CloseAll
open private population_of_matrix_unit from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Le2Close

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-- Local matter contribution at output mediator label `m` for probe `E_{r,s}`. -/
def matterBlock (ω : PMat) (W : Gate B) (m r s : Bus B) : PMat :=
  columnBlock W m r * ω * (columnBlock W m s)ᴴ

/-! ## Prefix Membership in `ctx.G` -/

theorem prefix_mem_G_of_3B3 [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (t : ℕ) :
    localCircuit (w.take t) ∈ ctx.G :=
  localCircuit_mem_G_of_3B3 ctx (w.take t) (fun l hl => hLeg.1 l (List.mem_of_mem_take hl))

theorem terminal_mul_prefix_mem_G_of_3B3 [Nonempty B] (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (t : ℕ) :
    ctx.T * localCircuit (w.take t) ∈ ctx.G :=
  ctx.hG_mul _ ctx.hT_mem _ (prefix_mem_G_of_3B3 ctx w hLeg t)

/-! ## Elementary Unitary-Row Extraction Helpers -/

private lemma compressedEffect_eq_trace_matterBlock (ω : PMat) (W : Gate B) (k s r : Bus B) :
    compressedEffect ω W k s r = (matterBlock ω W k r s).trace := by
  have h := population_of_matrix_unit (B := B) ω W k r s
  rw [Matrix.trace_mul_single] at h
  simpa [matterBlock] using h

private lemma normSq_eq_mul_star (z : ℂ) : (Complex.normSq z : ℂ) = z * star z := by
  simpa [mul_comm] using (Complex.mul_conj z).symm

private lemma unitary_row_eq_zero_of_sum_normSq_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : CMatrix ι ι) (hg : g * gᴴ = 1) (r : ι) (S : Finset ι)
    (hSum : ∑ c ∈ S, g r c * star (g r c) = 1) :
    ∀ c ∉ S, g r c = 0 := by
  have hTotal : ∑ c : ι, g r c * star (g r c) = 1 := by
    have h1 := congrFun (congrFun hg r) r
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
  have hComplC : ∑ c ∈ Sᶜ, g r c * star (g r c) = 0 := by
    have hSplit := Finset.sum_add_sum_compl S (fun c => g r c * star (g r c))
    rw [hSum, hTotal] at hSplit
    linear_combination hSplit
  have hComplR : ∑ c ∈ Sᶜ, Complex.normSq (g r c) = 0 := by
    have hRe := congrArg Complex.re hComplC
    rw [Complex.re_sum, Complex.zero_re] at hRe
    have hEq : (∑ c ∈ Sᶜ, (g r c * star (g r c)).re) = ∑ c ∈ Sᶜ, Complex.normSq (g r c) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← normSq_eq_mul_star, Complex.ofReal_re]
    linarith
  intro c hc
  have hMem : c ∈ Sᶜ := Finset.mem_compl.mpr hc
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg (g r x))).mp
    hComplR c hMem
  exact Complex.normSq_eq_zero.mp hZero

private lemma unitary_row_unique_of_unit_entry {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : CMatrix ι ι) (hg : g * gᴴ = 1) (r c₀ : ι)
    (hUnit : g r c₀ * star (g r c₀) = 1) :
    ∀ c ≠ c₀, g r c = 0 := by
  intro c hc
  apply unitary_row_eq_zero_of_sum_normSq_eq_one g hg r {c₀} (by simpa using hUnit)
  simpa using hc

private lemma qubit_ne_one_sub (c : Qubit) : c ≠ 1 - c := by
  fin_cases c <;> decide

private lemma qubit_one_sub_ne (c : Qubit) : 1 - c ≠ c :=
  (qubit_ne_one_sub c).symm

private lemma qubit_eq_or_eq_one_sub (a c : Qubit) : a = c ∨ a = 1 - c := by
  fin_cases a <;> fin_cases c <;> decide

private lemma sum_scale_mul_star (c1 c2 : ℂ) (f1 f2 : Path → ℂ) (ω : PMat) :
    (∑ x : Path, (∑ y : Path, c1 * f1 y * ω y x) * (star (f2 x) * star c2)) =
      (c1 * star c2) * ∑ x : Path, (∑ y : Path, f1 y * ω y x) * star (f2 x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  calc
    (∑ y : Path, c1 * f1 y * ω y x) * (star (f2 x) * star c2)
        = (c1 * ∑ y : Path, f1 y * ω y x) * (star (f2 x) * star c2) := by
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y _ => by ring
    _ = c1 * star c2 * ((∑ y : Path, f1 y * ω y x) * star (f2 x)) := by ring

/-! ## Law L2: Left Bus-Monomial Invariance -/

/-- **Law L2 (Single-Row Left Bus-Monomial Invariance):**
If row `j` of `V` has a unique nonzero mediator block `U` in column `u` with
`Uᴴ * U = 1`, then `compressedEffect ω (V * W) j = compressedEffect ω W u`. -/
theorem compressedEffect_left_monomial_row (ω : PMat) (V W : Gate B)
    (j u : Bus B) (U : PMat) (hU : Uᴴ * U = 1)
    (hRow : ∀ x : Bus B, columnBlock V j x = if x = u then U else 0) :
    compressedEffect ω (V * W) j = compressedEffect ω W u := by
  ext s r
  rw [compressedEffect_eq_trace_matterBlock, compressedEffect_eq_trace_matterBlock]
  have hMul (x : Bus B) : columnBlock (V * W) j x = U * columnBlock W u x := by
    rw [clock_block_mul, Finset.sum_eq_single u]
    · rw [hRow u, if_pos rfl]
    · intro y _ hy
      rw [hRow y, if_neg hy, Matrix.zero_mul]
    · simp
  simp only [matterBlock, hMul r, hMul s, Matrix.conjTranspose_mul]
  calc
    (U * columnBlock W u r * ω * ((columnBlock W u s)ᴴ * Uᴴ)).trace
        = (U * ((columnBlock W u r * ω * (columnBlock W u s)ᴴ) * Uᴴ)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((columnBlock W u r * ω * (columnBlock W u s)ᴴ) * Uᴴ * U).trace := by
          rw [Matrix.trace_mul_comm U]
    _ = ((columnBlock W u r * ω * (columnBlock W u s)ᴴ) * (Uᴴ * U)).trace := by
          rw [Matrix.mul_assoc]
    _ = (columnBlock W u r * ω * (columnBlock W u s)ᴴ).trace := by
          rw [hU, Matrix.mul_one]

/-- **Law L2 (Full Bus-Monomial Permutation Invariance):**
Under a left bus-monomial unitary `V = ∑_x U_x ⊗ |σ x⟩⟨x|`,
`compressedEffect ω (V * W) j = compressedEffect ω W (σ.symm j)`. -/
theorem compressedEffect_left_busMonomial (ω : PMat) (V W : Gate B)
    (σ : Equiv.Perm (Bus B)) (U : Bus B → PMat)
    (hU : ∀ x, (U x)ᴴ * U x = 1)
    (hV : ∀ m x, columnBlock V m x = if m = σ x then U x else 0) (j : Bus B) :
    compressedEffect ω (V * W) j = compressedEffect ω W (σ.symm j) := by
  apply compressedEffect_left_monomial_row ω V W j (σ.symm j) (U (σ.symm j)) (hU (σ.symm j))
  intro x
  rw [hV j x]
  by_cases hx : x = σ.symm j
  · subst hx; simp
  · have hne : j ≠ σ x := fun h => hx (by rw [h, Equiv.symm_apply_apply])
    simp [hx, hne]

/-- Row characterization for a non-split label `u ∉ Splus` of a unitary `IsR3SplitOrLocal` gate. -/
private lemma splitOrLocal_nonsplit_row (g : SiteGate B) (hg : g * gᴴ = 1)
    (u mu : Bus B) (Uu : CMatrix Qubit Qubit)
    (hUur : Uu * Uuᴴ = 1)
    (hCol : ∀ (b : Qubit) (m : Bus B) (a : Qubit), g (b, m) (a, u) = if m = mu then Uu b a else 0)
    (b a : Qubit) (x : Bus B) :
    g (b, mu) (a, x) = if x = u then Uu b a else 0 := by
  by_cases hx : x = u
  · subst hx; simp [hCol b mu a]
  · simp only [hx, ↓reduceIte]
    let S : Finset (Qubit × Bus B) := Finset.univ.image (fun a' : Qubit => (a', u))
    have hSum : ∑ c ∈ S, g (b, mu) c * star (g (b, mu) c) = 1 := by
      rw [Finset.sum_image (by intro a1 _ a2 _ h; exact (Prod.mk.inj h).1)]
      have h1 : ∑ a' : Qubit, Uu b a' * star (Uu b a') = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
          congrFun (congrFun hUur b) b
      simpa [hCol b mu] using h1
    have hNotMem : (a, x) ∉ S := by
      simp only [S, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq, not_exists]
      intro a' h; exact hx h.2.symm
    exact unitary_row_eq_zero_of_sum_normSq_eq_one g hg (b, mu) S hSum (a, x) hNotMem

/-- **Law L2 (Non-Split Label of `localLiftA`):**
For any non-split label `u ∉ Splus` of a unitary `IsR3SplitOrLocal g Splus` gate,
`compressedEffect ω (localLiftA g * W) mu = compressedEffect ω W u`. -/
theorem compressedEffect_left_splitOrLocalA_nonsplit (ω : PMat) (W : Gate B)
    (g : SiteGate B) (hg : g * gᴴ = 1)
    (u mu : Bus B) (Uu : CMatrix Qubit Qubit)
    (hUul : Uuᴴ * Uu = 1) (hUur : Uu * Uuᴴ = 1)
    (hCol : ∀ (b : Qubit) (m : Bus B) (a : Qubit), g (b, m) (a, u) = if m = mu then Uu b a else 0) :
    compressedEffect ω (localLiftA g * W) mu = compressedEffect ω W u := by
  let U : PMat := Uu ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUul, Matrix.one_mul, Matrix.one_kronecker_one]
  apply compressedEffect_left_monomial_row ω (localLiftA g) W mu u U hU
  intro x
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hRow := splitOrLocal_nonsplit_row g hg u mu Uu hUur hCol a1 a2 x
  by_cases hx : x = u
  · subst hx
    simp only [columnBlock, Matrix.of_apply, localLiftA_apply, hRow, ↓reduceIte, U,
      Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]
  · simp [columnBlock, localLiftA_apply, hRow, hx]

/-- **Law L2 (Non-Split Label of `localLiftB`):**
For any non-split label `u ∉ Splus` of a unitary `IsR3SplitOrLocal h Splus` gate,
`compressedEffect ω (localLiftB h * W) mu = compressedEffect ω W u`. -/
theorem compressedEffect_left_splitOrLocalB_nonsplit (ω : PMat) (W : Gate B)
    (h : SiteGate B) (hh : h * hᴴ = 1)
    (u mu : Bus B) (Uu : CMatrix Qubit Qubit)
    (hUul : Uuᴴ * Uu = 1) (hUur : Uu * Uuᴴ = 1)
    (hCol : ∀ (b : Qubit) (m : Bus B) (a : Qubit), h (b, m) (a, u) = if m = mu then Uu b a else 0) :
    compressedEffect ω (localLiftB h * W) mu = compressedEffect ω W u := by
  let U : PMat := (1 : CMatrix Qubit Qubit) ⊗ₖ Uu
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, hUul, Matrix.one_mul, Matrix.one_kronecker_one]
  apply compressedEffect_left_monomial_row ω (localLiftB h) W mu u U hU
  intro x
  ext ⟨a1, b1⟩ ⟨a2, b2⟩
  have hRow := splitOrLocal_nonsplit_row h hh u mu Uu hUur hCol b1 b2 x
  by_cases hx : x = u
  · subst hx
    simp only [columnBlock, Matrix.of_apply, localLiftB_apply, hRow, ↓reduceIte, U,
      Matrix.kroneckerMap_apply, Matrix.one_apply]
  · simp [columnBlock, localLiftB_apply, hRow, hx]

/-! ## Split-Pair Row & Column-Block Formulas -/

private lemma split_row_m_entry (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m : Bus B) (cu a₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hGu : g (cu, m) (a₀, u) = φ) (hGj : g (1 - cu, m) (a₀, j) = ψ)
    (b a : Qubit) (x : Bus B) :
    g (b, m) (a, x) =
      if b = cu ∧ a = a₀ ∧ x = u then φ
      else if b = 1 - cu ∧ a = a₀ ∧ x = j then ψ
      else 0 := by
  rcases qubit_eq_or_eq_one_sub b cu with hb | hb
  · subst hb
    by_cases hax : a = a₀ ∧ x = u
    · rcases hax with ⟨rfl, rfl⟩; simp [hGu]
    · have hne : (a, x) ≠ (a₀, u) := fun h => hax (Prod.mk.inj h)
      have h0 : g (b, m) (a, x) = 0 :=
        unitary_row_unique_of_unit_entry g hg (b, m) (a₀, u) (by rw [hGu]; exact hφ) (a, x) hne
      simp [h0, hax, qubit_ne_one_sub b]
  · subst hb
    by_cases hax : a = a₀ ∧ x = j
    · rcases hax with ⟨rfl, rfl⟩
      simp [hGj, qubit_one_sub_ne cu]
    · have hne : (a, x) ≠ (a₀, j) := fun h => hax (Prod.mk.inj h)
      have h0 : g (1 - cu, m) (a, x) = 0 :=
        unitary_row_unique_of_unit_entry g hg (1 - cu, m) (a₀, j) (by rw [hGj]; exact hψ) (a, x) hne
      simp [h0, hax, qubit_one_sub_ne cu]

private lemma columnBlock_localLiftA_split_row (W : Gate B) (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m : Bus B) (cu a₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hGu : g (cu, m) (a₀, u) = φ) (hGj : g (1 - cu, m) (a₀, j) = ψ)
    (r : Bus B) (a b : Qubit) (q : Path) :
    columnBlock (localLiftA g * W) m r (a, b) q =
      if a = cu then φ * columnBlock W u r (a₀, b) q
      else ψ * columnBlock W j r (a₀, b) q := by
  rw [clock_block_mul]
  simp only [Matrix.sum_apply, Matrix.mul_apply, columnBlock, Matrix.of_apply]
  have hRow := split_row_m_entry g hg u j m cu a₀ φ ψ hφ hψ hGu hGj
  rcases qubit_eq_or_eq_one_sub a cu with ha | ha
  · subst ha
    rw [if_pos rfl]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single (a₀, b)]
      · simp [hRow]
      · rintro ⟨a', b'⟩ _ hne
        by_cases hb : b = b'
        · subst hb
          have ha' : a' ≠ a₀ := fun h => hne (by simp [h])
          simp [hRow, ha', qubit_ne_one_sub a]
        · simp [hb]
      · simp
    · intro x _ hxu
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a', b'⟩
      simp [hRow, hxu, qubit_ne_one_sub a]
    · simp
  · subst ha
    rw [if_neg (qubit_one_sub_ne cu)]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (a₀, b)]
      · simp [hRow, qubit_one_sub_ne cu]
      · rintro ⟨a', b'⟩ _ hne
        by_cases hb : b = b'
        · subst hb
          have ha' : a' ≠ a₀ := fun h => hne (by simp [h])
          simp [hRow, ha', qubit_one_sub_ne cu]
        · simp [hb]
      · simp
    · intro x _ hxj
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a', b'⟩
      simp [hRow, hxj, qubit_one_sub_ne cu]
    · simp

private lemma columnBlock_localLiftB_split_row (W : Gate B) (h : SiteGate B) (hh : h * hᴴ = 1)
    (u j m : Bus B) (cu b₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hHu : h (cu, m) (b₀, u) = φ) (hHj : h (1 - cu, m) (b₀, j) = ψ)
    (r : Bus B) (a b : Qubit) (q : Path) :
    columnBlock (localLiftB h * W) m r (a, b) q =
      if b = cu then φ * columnBlock W u r (a, b₀) q
      else ψ * columnBlock W j r (a, b₀) q := by
  rw [clock_block_mul]
  simp only [Matrix.sum_apply, Matrix.mul_apply, columnBlock, Matrix.of_apply]
  have hRow := split_row_m_entry h hh u j m cu b₀ φ ψ hφ hψ hHu hHj
  rcases qubit_eq_or_eq_one_sub b cu with hb | hb
  · subst hb
    rw [if_pos rfl]
    rw [Finset.sum_eq_single u]
    · rw [Finset.sum_eq_single (a, b₀)]
      · simp [hRow]
      · rintro ⟨a', b'⟩ _ hne
        by_cases ha : a = a'
        · subst ha
          have hb' : b' ≠ b₀ := fun h => hne (by simp [h])
          simp [hRow, hb', qubit_ne_one_sub b]
        · simp [ha]
      · simp
    · intro x _ hxu
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a', b'⟩
      simp [hRow, hxu, qubit_ne_one_sub b]
    · simp
  · subst hb
    rw [if_neg (qubit_one_sub_ne cu)]
    rw [Finset.sum_eq_single j]
    · rw [Finset.sum_eq_single (a, b₀)]
      · simp [hRow, qubit_one_sub_ne cu]
      · rintro ⟨a', b'⟩ _ hne
        by_cases ha : a = a'
        · subst ha
          have hb' : b' ≠ b₀ := fun h => hne (by simp [h])
          simp [hRow, hb', qubit_one_sub_ne cu]
        · simp [ha]
      · simp
    · intro x _ hxj
      refine Finset.sum_eq_zero fun p _ => ?_
      rcases p with ⟨a', b'⟩
      simp [hRow, hxj, qubit_one_sub_ne cu]
    · simp

private lemma matterBlock_localLiftA_split_entry (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m : Bus B) (cu a₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hGu : g (cu, m) (a₀, u) = φ) (hGj : g (1 - cu, m) (a₀, j) = ψ)
    (r s : Bus B) (a1 b1 a2 b2 : Qubit) :
    matterBlock ω (localLiftA g * W) m r s (a1, b1) (a2, b2) =
      if a1 = cu then
        if a2 = cu then
          (columnBlock W u r * ω * (columnBlock W u s)ᴴ) (a₀, b1) (a₀, b2)
        else
          (φ * star ψ) * (columnBlock W u r * ω * (columnBlock W j s)ᴴ) (a₀, b1) (a₀, b2)
      else
        if a2 = cu then
          (ψ * star φ) * (columnBlock W j r * ω * (columnBlock W u s)ᴴ) (a₀, b1) (a₀, b2)
        else
          (columnBlock W j r * ω * (columnBlock W j s)ᴴ) (a₀, b1) (a₀, b2) := by
  have hL := columnBlock_localLiftA_split_row W g hg u j m cu a₀ φ ψ hφ hψ hGu hGj
  simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, hL]
  by_cases ha1 : a1 = cu <;> by_cases ha2 : a2 = cu
  · simp only [ha1, ha2, ↓reduceIte, star_mul]
    rw [sum_scale_mul_star φ φ (fun y => columnBlock W u r (a₀, b1) y)
      (fun x => columnBlock W u s (a₀, b2) x) ω, hφ, one_mul]
  · simp only [ha1, ha2, ↓reduceIte, star_mul]
    exact sum_scale_mul_star φ ψ (fun y => columnBlock W u r (a₀, b1) y)
      (fun x => columnBlock W j s (a₀, b2) x) ω
  · simp only [ha1, ha2, ↓reduceIte, star_mul]
    exact sum_scale_mul_star ψ φ (fun y => columnBlock W j r (a₀, b1) y)
      (fun x => columnBlock W u s (a₀, b2) x) ω
  · simp only [ha1, ha2, ↓reduceIte, star_mul]
    rw [sum_scale_mul_star ψ ψ (fun y => columnBlock W j r (a₀, b1) y)
      (fun x => columnBlock W j s (a₀, b2) x) ω, hψ, one_mul]

private lemma matterBlock_localLiftB_split_entry (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m : Bus B) (cu b₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hHu : h (cu, m) (b₀, u) = φ) (hHj : h (1 - cu, m) (b₀, j) = ψ)
    (r s : Bus B) (a1 b1 a2 b2 : Qubit) :
    matterBlock ω (localLiftB h * W) m r s (a1, b1) (a2, b2) =
      if b1 = cu then
        if b2 = cu then
          (columnBlock W u r * ω * (columnBlock W u s)ᴴ) (a1, b₀) (a2, b₀)
        else
          (φ * star ψ) * (columnBlock W u r * ω * (columnBlock W j s)ᴴ) (a1, b₀) (a2, b₀)
      else
        if b2 = cu then
          (ψ * star φ) * (columnBlock W j r * ω * (columnBlock W u s)ᴴ) (a1, b₀) (a2, b₀)
        else
          (columnBlock W j r * ω * (columnBlock W j s)ᴴ) (a1, b₀) (a2, b₀) := by
  have hL := columnBlock_localLiftB_split_row W h hh u j m cu b₀ φ ψ hφ hψ hHu hHj
  simp only [matterBlock, Matrix.mul_apply, Matrix.conjTranspose_apply, hL]
  by_cases hb1 : b1 = cu <;> by_cases hb2 : b2 = cu
  · simp only [hb1, hb2, ↓reduceIte, star_mul]
    rw [sum_scale_mul_star φ φ (fun y => columnBlock W u r (a1, b₀) y)
      (fun x => columnBlock W u s (a2, b₀) x) ω, hφ, one_mul]
  · simp only [hb1, hb2, ↓reduceIte, star_mul]
    exact sum_scale_mul_star φ ψ (fun y => columnBlock W u r (a1, b₀) y)
      (fun x => columnBlock W j s (a2, b₀) x) ω
  · simp only [hb1, hb2, ↓reduceIte, star_mul]
    exact sum_scale_mul_star ψ φ (fun y => columnBlock W j r (a1, b₀) y)
      (fun x => columnBlock W u s (a2, b₀) x) ω
  · simp only [hb1, hb2, ↓reduceIte, star_mul]
    rw [sum_scale_mul_star ψ ψ (fun y => columnBlock W j r (a1, b₀) y)
      (fun x => columnBlock W j s (a2, b₀) x) ω, hψ, one_mul]

private lemma sum_qubit_eq_cu_add_one_sub (cu : Qubit) (f : Qubit → ℂ) :
    ∑ a : Qubit, f a = f cu + f (1 - cu) := by
  fin_cases cu <;> simp [Fin.sum_univ_two, add_comm]

/-! ## Law L3: Split Site Resolution (Population) -/

/-- **Law L3 (Alice Split Site Resolution, Output `m_a`):**
At output `m` receiving slice `a₀` of split pair `(u, j)` under `localLiftA g`,
the `(u, j)` cross-term vanishes identically and the population is the sum of the
`a₀`-th Alice-site slice traces of `u` and `j`. -/
theorem compressedEffect_left_splitA_slice (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m : Bus B) (cu a₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hGu : g (cu, m) (a₀, u) = φ) (hGj : g (1 - cu, m) (a₀, j) = ψ)
    (s r : Bus B) :
    compressedEffect ω (localLiftA g * W) m s r =
      ∑ b : Qubit,
        (matterBlock ω W u r s (a₀, b) (a₀, b) + matterBlock ω W j r s (a₀, b) (a₀, b)) := by
  rw [compressedEffect_eq_trace_matterBlock]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [sum_qubit_eq_cu_add_one_sub cu]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m cu a₀ φ ψ hφ hψ hGu hGj r s cu b cu b]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m cu a₀ φ ψ hφ hψ hGu hGj r s (1 - cu) b (1 - cu) b]
  simp [matterBlock, qubit_one_sub_ne cu]

/-- **Law L3 (Alice Split Sum Identity):**
`D_{m0}(localLiftA g * W) + D_{m1}(localLiftA g * W) = D_u(W) + D_j(W)`. -/
theorem compressedEffect_left_splitA_sum (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1) :
    compressedEffect ω (localLiftA g * W) m0 + compressedEffect ω (localLiftA g * W) m1 =
      compressedEffect ω W u + compressedEffect ω W j := by
  ext s r
  simp only [Matrix.add_apply]
  rw [compressedEffect_left_splitA_slice ω W g hg u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hGu0 hGj0 s r]
  rw [compressedEffect_left_splitA_slice ω W g hg u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hGu1 hGj1 s r]
  rw [compressedEffect_eq_trace_matterBlock ω W u s r, compressedEffect_eq_trace_matterBlock ω W j s r]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

/-- **Law L3 (Bob Split Site Resolution, Output `m_b`):**
At output `m` receiving slice `b₀` of split pair `(u, j)` under `localLiftB h`,
the `(u, j)` cross-term vanishes identically and the population is the sum of the
`b₀`-th Bob-site slice traces of `u` and `j`. -/
theorem compressedEffect_left_splitB_slice (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m : Bus B) (cu b₀ : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hHu : h (cu, m) (b₀, u) = φ) (hHj : h (1 - cu, m) (b₀, j) = ψ)
    (s r : Bus B) :
    compressedEffect ω (localLiftB h * W) m s r =
      ∑ a : Qubit,
        (matterBlock ω W u r s (a, b₀) (a, b₀) + matterBlock ω W j r s (a, b₀) (a, b₀)) := by
  rw [compressedEffect_eq_trace_matterBlock]
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [sum_qubit_eq_cu_add_one_sub cu]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m cu b₀ φ ψ hφ hψ hHu hHj r s a cu a cu]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m cu b₀ φ ψ hφ hψ hHu hHj r s a (1 - cu) a (1 - cu)]
  simp [matterBlock, qubit_one_sub_ne cu]

/-- **Law L3 (Bob Split Sum Identity):**
`D_{m0}(localLiftB h * W) + D_{m1}(localLiftB h * W) = D_u(W) + D_j(W)`. -/
theorem compressedEffect_left_splitB_sum (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1) :
    compressedEffect ω (localLiftB h * W) m0 + compressedEffect ω (localLiftB h * W) m1 =
      compressedEffect ω W u + compressedEffect ω W j := by
  ext s r
  simp only [Matrix.add_apply]
  rw [compressedEffect_left_splitB_slice ω W h hh u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hHu0 hHj0 s r]
  rw [compressedEffect_left_splitB_slice ω W h hh u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hHu1 hHj1 s r]
  rw [compressedEffect_eq_trace_matterBlock ω W u s r, compressedEffect_eq_trace_matterBlock ω W j s r]
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  ring

/-! ## Law L3-MAT: Split Matter Cross-Term (`Z_site`-Twisted Difference) -/

/-- **Law L3-MAT (Alice Split Diagonal Block `u`):**
The `(cu, cu)` Alice block of `M_{m0}(localLiftA g * W) + M_{m1}(localLiftA g * W)`
equals the Alice partial trace `∑ a, M_u(W) (a, b1) (a, b2)`. -/
theorem matterBlock_splitA_sum_diag_u (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (b1 b2 : Qubit) :
    (matterBlock ω (localLiftA g * W) m0 r s + matterBlock ω (localLiftA g * W) m1 r s)
        (cu, b1) (cu, b2) =
      ∑ a : Qubit, matterBlock ω W u r s (a, b1) (a, b2) := by
  simp only [Matrix.add_apply, Fin.sum_univ_two]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hGu0 hGj0 r s cu b1 cu b2]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hGu1 hGj1 r s cu b1 cu b2]
  simp [matterBlock]

/-- **Law L3-MAT (Alice Split Diagonal Block `j`):**
The `(1 - cu, 1 - cu)` Alice block of `M_{m0}(localLiftA g * W) + M_{m1}(localLiftA g * W)`
equals the Alice partial trace `∑ a, M_j(W) (a, b1) (a, b2)`. -/
theorem matterBlock_splitA_sum_diag_j (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (b1 b2 : Qubit) :
    (matterBlock ω (localLiftA g * W) m0 r s + matterBlock ω (localLiftA g * W) m1 r s)
        (1 - cu, b1) (1 - cu, b2) =
      ∑ a : Qubit, matterBlock ω W j r s (a, b1) (a, b2) := by
  simp only [Matrix.add_apply, Fin.sum_univ_two]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hGu0 hGj0 r s (1 - cu) b1 (1 - cu) b2]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hGu1 hGj1 r s (1 - cu) b1 (1 - cu) b2]
  simp [matterBlock, qubit_one_sub_ne cu]

/-- **Law L3-MAT (Alice Split Off-Diagonal `Z_A`-Twisted Cross-Term):**
Under the `IsR3SplitOrLocal` phase-opposition relation `star ψ1 * φ1 = -(star ψ0 * φ0)`,
the `(cu, 1 - cu)` Alice block of `M_{m0}(localLiftA g * W) + M_{m1}(localLiftA g * W)`
equals `(φ0 * star ψ0)` times the `Z_A`-twisted difference between the `0`- and `1`-slices
of `W_{u,r} ω W_{j,s}ᴴ`. -/
theorem matterBlock_splitA_sum_offdiag (ω : PMat) (W : Gate B) (g : SiteGate B)
    (hg : g * gᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (b1 b2 : Qubit) :
    (matterBlock ω (localLiftA g * W) m0 r s + matterBlock ω (localLiftA g * W) m1 r s)
        (cu, b1) (1 - cu, b2) =
      (φ0 * star ψ0) *
        ((columnBlock W u r * ω * (columnBlock W j s)ᴴ) (0, b1) (0, b2) -
         (columnBlock W u r * ω * (columnBlock W j s)ᴴ) (1, b1) (1, b2)) := by
  simp only [Matrix.add_apply]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hGu0 hGj0 r s cu b1 (1 - cu) b2]
  rw [matterBlock_localLiftA_split_entry ω W g hg u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hGu1 hGj1 r s cu b1 (1 - cu) b2]
  simp only [↓reduceIte, qubit_one_sub_ne cu]
  have hOpp' : φ1 * star ψ1 = -(φ0 * star ψ0) := by
    linear_combination hOpp
  rw [hOpp']
  ring

/-- **Law L3-MAT (Bob Split Diagonal Block `u`):** -/
theorem matterBlock_splitB_sum_diag_u (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (a1 a2 : Qubit) :
    (matterBlock ω (localLiftB h * W) m0 r s + matterBlock ω (localLiftB h * W) m1 r s)
        (a1, cu) (a2, cu) =
      ∑ b : Qubit, matterBlock ω W u r s (a1, b) (a2, b) := by
  simp only [Matrix.add_apply, Fin.sum_univ_two]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hHu0 hHj0 r s a1 cu a2 cu]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hHu1 hHj1 r s a1 cu a2 cu]
  simp [matterBlock]

/-- **Law L3-MAT (Bob Split Diagonal Block `j`):** -/
theorem matterBlock_splitB_sum_diag_j (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (a1 a2 : Qubit) :
    (matterBlock ω (localLiftB h * W) m0 r s + matterBlock ω (localLiftB h * W) m1 r s)
        (a1, 1 - cu) (a2, 1 - cu) =
      ∑ b : Qubit, matterBlock ω W j r s (a1, b) (a2, b) := by
  simp only [Matrix.add_apply, Fin.sum_univ_two]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hHu0 hHj0 r s a1 (1 - cu) a2 (1 - cu)]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hHu1 hHj1 r s a1 (1 - cu) a2 (1 - cu)]
  simp [matterBlock, qubit_one_sub_ne cu]

/-- **Law L3-MAT (Bob Split Off-Diagonal `Z_B`-Twisted Cross-Term):** -/
theorem matterBlock_splitB_sum_offdiag (ω : PMat) (W : Gate B) (h : SiteGate B)
    (hh : h * hᴴ = 1) (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hOpp : star ψ1 * φ1 = -(star ψ0 * φ0))
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1)
    (r s : Bus B) (a1 a2 : Qubit) :
    (matterBlock ω (localLiftB h * W) m0 r s + matterBlock ω (localLiftB h * W) m1 r s)
        (a1, cu) (a2, 1 - cu) =
      (φ0 * star ψ0) *
        ((columnBlock W u r * ω * (columnBlock W j s)ᴴ) (a1, 0) (a2, 0) -
         (columnBlock W u r * ω * (columnBlock W j s)ᴴ) (a1, 1) (a2, 1)) := by
  simp only [Matrix.add_apply]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m0 cu 0 φ0 ψ0 hφ0 hψ0 hHu0 hHj0 r s a1 cu a2 (1 - cu)]
  rw [matterBlock_localLiftB_split_entry ω W h hh u j m1 cu 1 φ1 ψ1 hφ1 hψ1 hHu1 hHj1 r s a1 cu a2 (1 - cu)]
  simp only [↓reduceIte, qubit_one_sub_ne cu]
  have hOpp' : φ1 * star ψ1 = -(φ0 * star ψ0) := by
    linear_combination hOpp
  rw [hOpp']
  ring

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixSplit3B3
