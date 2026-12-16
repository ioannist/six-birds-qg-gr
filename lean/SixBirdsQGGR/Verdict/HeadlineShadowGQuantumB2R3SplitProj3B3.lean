import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PrefixMatter3B3
import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish

/-! # Exact Split-Projector Localization, Signed-Packet Span, Bus-Permutation Rigidity & Full-Sum PPT Return (`3B-III`)

Mechanizes the uniform arbitrary-bus (`[Fintype B] [DecidableEq B] [Nonempty B]`)
algebraic laws of `ROUTE-B2-R3-3B3-SIGNED-PACKET-ORBIT-PPT`:

1. **Exact Split-Projector Localization Identities (`splitA_*`, `splitB_*`):**
   For every unitary site-`s` split gate `L` with split pair `(u, j) ↦ (m₀, m₁)` and color `c_u`:
   - `Lᴴ * (P_{m0} - P_{m1}) * L = Z_s ⊗ₖ (Q_u + Q_j)`
   - `Lᴴ * (P_{m0} + P_{m1}) * L = P_u + P_j`
   - `2 • (Lᴴ * P_{m0} * L) - P_u - P_j = Z_s ⊗ₖ (Q_u + Q_j)`
   - `L * (P_u - P_j) * Lᴴ = ((-1)^{c_u} • Z_s) ⊗ₖ (Q_{m0} + Q_{m1})`
   - `L * (P_u + P_j) * Lᴴ = P_{m0} + P_{m1}`
   proved for both Alice and Bob directly from `IsR3SplitOrLocal` and unitarity.

2. **Exact Signed-Packet Observable Span (`InSignedPacketSpan`):**
   Complex linear span of `{A ⊗ₖ 1}` and `{I_4 ⊗ₖ Q_k}` closed under `O ↦ Wᴴ * O * W` for
   all `W ∈ ctx.G`. Unconditionally annihilates the strict shadow kernel and lands in
   `InStrictB2L H`. Captures `split_pair` localized `Z_s ⊗ (Q_u + Q_j)` observables,
   `T * l^{±1}` / `l^{±1} * T`, `D`-conjugates, and 1-step bus-diagonal control localization.

3. **Uniform Odd-Cycle vs. Bipartite Pair-Sum Graph Elimination:**
   For any accessible pair-sum graph on `Bus B`, any walk of length `d` from `u` to `v`
   yields `A ⊗ₖ (Q_u - (-1)^d Q_v) ∈ InSignedPacketSpan ctx`, and any odd closed walk yields
   the exact singleton `A ⊗ₖ Q_v ∈ InSignedPacketSpan ctx` on the entire connected component.

4. **Pure Bus-Permutation `H`-Automorphism Rigidity (`r3_3B3_busPerm_preserves_H_prop`):**
   Every pure bus permutation `1 ⊗ₖ P_σ ∈ ctx.G` must preserve `H` up to a nonzero scalar;
   any bus permutation moving an `H`-edge to a non-edge immediately yields `False`.

5. **Exact Full-Sum Partial-Transpose Identity & Native `A_T = 0` PPT Return:**
   Proves `PT(partialTraceRight (T (ω ⊗ ρ) Tᴴ)) = ∑ i, ρ i i • PT(M_{ii}) + tr(H ρ) • PT(A_T)`
   unconditionally for arbitrary `B`, returning `¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)`
   when `A_T = 0` and occupied basis outputs are PPT (or via `r3_3B3_labelwise_partition_ppt`
   or any `InSignedPacketSpan` defect).
-/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SplitProj3B3

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQFTExclusion hiding localLiftA_apply localLiftB_apply
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Le2FinishAll
open HeadlineShadowGQuantumB2NativeComponents HeadlineShadowGQuantumB2NativeComponentsClose
open HeadlineShadowGQuantumB2R3Uncond (columnBlock)
open HeadlineShadowGQuantumB2R3CloseAll
open HeadlineShadowGQuantumB2R3Finish3B3
open HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3PrefixMatter3B3

open private compressedObservable_trace from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Finish3B3

private abbrev Bus (B : Type) := Qubit × B
private abbrev PMat := CMatrix Path Path
private abbrev Gate (B : Type) := CMatrix (Whole (Bus B)) (Whole (Bus B))
private abbrev SiteGate (B : Type) := CMatrix (Qubit × Bus B) (Qubit × Bus B)

variable {B : Type} [Fintype B] [DecidableEq B]

/-! ## Section 1: Exact Split-Projector Localization Identities (Alice & Bob, Arbitrary `B`) -/

/-- Individual terminal population projector `P_k = I_4 ⊗ₖ |k⟩⟨k|`. -/
def busProj (k : Bus B) : Gate B :=
  (1 : PMat) ⊗ₖ Matrix.single k k (1 : ℂ)

/-- Single-qubit Pauli `Z` on Alice: `Z_A = Z_2 ⊗ₖ I_2`. -/
def siteZA : PMat :=
  Matrix.of fun p q : Path => if p = q then (if p.1 = 0 then (1 : ℂ) else -1) else 0

/-- Single-qubit Pauli `Z` on Bob: `Z_B = I_2 ⊗ₖ Z_2`. -/
def siteZB : PMat :=
  Matrix.of fun p q : Path => if p = q then (if p.2 = 0 then (1 : ℂ) else -1) else 0

/-- Unitary row uniqueness: if `g * gᴴ = 1` and entry `g r c₀` has unit modulus squared `1`,
then every other entry `g r c` (`c ≠ c₀`) in row `r` vanishes identically. -/
private lemma unitary_row_unique {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : CMatrix ι ι) (hg : g * gᴴ = 1) (r c₀ : ι) (hUnit : g r c₀ * star (g r c₀) = 1)
    (c : ι) (hc : c ≠ c₀) :
    g r c = 0 := by
  have hRow : ∑ x : ι, g r x * star (g r x) = 1 := by
    have h := congrFun (congrFun hg r) r
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h
  have hSumRe : ∑ x : ι, Complex.normSq (g r x) = 1 := by
    have hRe := congrArg Complex.re hRow
    rw [Complex.re_sum] at hRe
    have hTerm : ∀ x : ι, (g r x * star (g r x)).re = Complex.normSq (g r x) := by
      intro x
      change (g r x * (starRingEnd ℂ) (g r x)).re = Complex.normSq (g r x)
      rw [Complex.mul_conj, Complex.ofReal_re]
    simpa [hTerm] using hRe
  have hUnitRe : Complex.normSq (g r c₀) = 1 := by
    have hRe := congrArg Complex.re hUnit
    change (g r c₀ * (starRingEnd ℂ) (g r c₀)).re = (1 : ℂ).re at hRe
    rw [Complex.mul_conj, Complex.ofReal_re] at hRe
    simpa using hRe
  have hRestZero : ∑ x ∈ Finset.univ.erase c₀, Complex.normSq (g r x) = 0 := by
    have hSplit := Finset.add_sum_erase Finset.univ (fun x => Complex.normSq (g r x))
      (Finset.mem_univ c₀)
    linarith
  have hNonneg : ∀ x ∈ Finset.univ.erase c₀, 0 ≤ Complex.normSq (g r x) :=
    fun x _ => Complex.normSq_nonneg _
  have hZeroSq : Complex.normSq (g r c) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg hNonneg).mp hRestZero c
      (Finset.mem_erase.mpr ⟨hc, Finset.mem_univ c⟩)
  exact Complex.normSq_eq_zero.mp hZeroSq

private lemma split_row_formula (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m0 m1 : Bus B) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1) :
    (∀ x, g (cu, m0) x = if x = (0, u) then φ0 else 0) ∧
    (∀ x, g (1 - cu, m0) x = if x = (0, j) then ψ0 else 0) ∧
    (∀ x, g (cu, m1) x = if x = (1, u) then φ1 else 0) ∧
    (∀ x, g (1 - cu, m1) x = if x = (1, j) then ψ1 else 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    by_cases hx : x = (0, u)
    · subst hx; simpa using hGu0
    · rw [if_neg hx]
      exact unitary_row_unique g hg (cu, m0) (0, u) (by rwa [hGu0]) x hx
  · intro x
    by_cases hx : x = (0, j)
    · subst hx; simpa using hGj0
    · rw [if_neg hx]
      exact unitary_row_unique g hg (1 - cu, m0) (0, j) (by rwa [hGj0]) x hx
  · intro x
    by_cases hx : x = (1, u)
    · subst hx; simpa using hGu1
    · rw [if_neg hx]
      exact unitary_row_unique g hg (cu, m1) (1, u) (by rwa [hGu1]) x hx
  · intro x
    by_cases hx : x = (1, j)
    · subst hx; simpa using hGj1
    · rw [if_neg hx]
      exact unitary_row_unique g hg (1 - cu, m1) (1, j) (by rwa [hGj1]) x hx

private lemma mul_busProj_mul (A C : Gate B) (k : Bus B) (r c : Whole (Bus B)) :
    (A * busProj k * C) r c = ∑ p : Path, A r (p, k) * C (p, k) c := by
  simp only [Matrix.mul_apply, busProj, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Matrix.single_apply]
  rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_comm]
  rw [Finset.sum_eq_single k]
  · refine Finset.sum_congr rfl fun p _ => ?_
    congr 1
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro x _ hx; simp [Ne.symm hx]
      · simp
    · intro q _ hq
      refine Finset.sum_eq_zero fun x _ => ?_
      simp [hq]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun p _ => ?_
    have hZ : (∑ z : Whole (Bus B),
        A r z * ((if z.1 = p then (1 : ℂ) else 0) * (if k = z.2 ∧ k = m then 1 else 0))) = 0 := by
      refine Finset.sum_eq_zero fun z _ => ?_
      simp [Ne.symm hm]
    simpa using congrArg (· * C (p, m) c) hZ
  · simp

private lemma conj_mul_self_eq_one {z : ℂ} (h : z * star z = 1) : (starRingEnd ℂ) z * z = 1 := by
  have h' : z * (starRingEnd ℂ) z = 1 := h
  rwa [mul_comm] at h'

private lemma splitA_pullback_single (g : SiteGate B)
    (t0 : Qubit) (u j m : Bus B) (huj : u ≠ j) (cu : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hR0 : ∀ x, g (cu, m) x = if x = (t0, u) then φ else 0)
    (hR1 : ∀ x, g (1 - cu, m) x = if x = (t0, j) then ψ else 0) :
    (localLiftA g)ᴴ * busProj m * localLiftA g =
      Matrix.of fun (r c : Whole (Bus B)) =>
        if r = c ∧ r.1.1 = t0 ∧ (r.2 = u ∨ r.2 = j) then (1 : ℂ) else 0 := by
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  rw [mul_busProj_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  have hPair : ∀ f : Qubit → ℂ, ∑ a : Qubit, f a = f cu + f (1 - cu) := by
    intro f; fin_cases cu <;> simp [Fin.sum_univ_two, add_comm]
  rw [hPair]
  have hB (a : Qubit) :
      (∑ b : Qubit,
        star (localLiftA g ((a, b), m) ((a1, b1), x1)) * localLiftA g ((a, b), m) ((a2, b2), x2)) =
      (if b1 = b2 then star (g (a, m) (a1, x1)) * g (a, m) (a2, x2) else 0) := by
    rw [Finset.sum_eq_single b1]
    · by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb]
    · intro b _ hbb; simp [hbb]
    · simp
  rw [hB cu, hB (1 - cu), hR0 (a1, x1), hR0 (a2, x2), hR1 (a1, x1), hR1 (a2, x2)]
  have hφ' := conj_mul_self_eq_one hφ
  have hψ' := conj_mul_self_eq_one hψ
  by_cases hb : b1 = b2
  · subst hb
    by_cases h1 : a1 = t0 ∧ x1 = u
    · obtain ⟨ha1, hx1⟩ := h1; subst a1; subst x1
      by_cases h2 : a2 = t0 ∧ x2 = u
      · obtain ⟨ha2, hx2⟩ := h2; subst a2; subst x2
        simp [huj, hφ']
      · have hNot : ¬ (t0 = a2 ∧ u = x2) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        simp [huj, h2, hNot]
    · by_cases h1' : a1 = t0 ∧ x1 = j
      · obtain ⟨ha1, hx1⟩ := h1'; subst a1; subst x1
        by_cases h2' : a2 = t0 ∧ x2 = j
        · obtain ⟨ha2, hx2⟩ := h2'; subst a2; subst x2
          simp [huj.symm, hψ']
        · have hNot : ¬ (t0 = a2 ∧ j = x2) := fun h => h2' ⟨h.1.symm, h.2.symm⟩
          simp [huj.symm, h2', hNot]
      · simp only [Prod.mk.injEq, h1, h1', ↓reduceIte, star_zero, zero_mul, add_zero]
        symm
        rw [if_neg]
        rintro ⟨_, ha, hx | hx⟩
        · exact h1 ⟨ha, hx⟩
        · exact h1' ⟨ha, hx⟩
  · have hNe : ((a1, b1), x1) ≠ ((a2, b2), x2) := fun h => hb (congrArg (fun z => z.1.2) h)
    simp [hb, hNe]

/-- **Split-Projector Localization Law 1A (Alice Pullback Difference):**
`Lᴴ * (P_{m0} - P_{m1}) * L = Z_A ⊗ₖ (Q_u + Q_j)`. -/
theorem splitA_pullback_proj_sub (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1) :
    (localLiftA g)ᴴ * (busProj m0 - busProj m1) * localLiftA g =
      siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
  obtain ⟨hR00, hR01, hR10, hR11⟩ := split_row_formula g hg u j m0 m1 cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1
  rw [Matrix.mul_sub, Matrix.sub_mul,
    splitA_pullback_single g 0 u j m0 huj cu φ0 ψ0 hφ0 hψ0 hR00 hR01,
    splitA_pullback_single g 1 u j m1 huj cu φ1 ψ1 hφ1 hψ1 hR10 hR11]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.add_apply,
    Matrix.single_apply, siteZA]
  by_cases heq : ((a1, b1), x1) = ((a2, b2), x2)
  · obtain ⟨hp, hx⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hx
    by_cases hxu : x1 = u
    · subst x1; fin_cases a1 <;> simp [huj, huj.symm]
    · by_cases hxj : x1 = j
      · subst x1; fin_cases a1 <;> simp [huj, huj.symm]
      · fin_cases a1 <;> simp [hxu, hxj, Ne.symm hxu, Ne.symm hxj]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ x1 ≠ x2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hx
    · simp [heq, hp]
    · have hu1 : ¬ (u = x1 ∧ u = x2) := fun h => hx (h.1.symm.trans h.2)
      have hj1 : ¬ (j = x1 ∧ j = x2) := fun h => hx (h.1.symm.trans h.2)
      simp [heq, hu1, hj1]

/-- **Split-Projector Localization Law 2A (Alice Pullback Sum):**
`Lᴴ * (P_{m0} + P_{m1}) * L = P_u + P_j`. -/
theorem splitA_pullback_proj_add (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1) :
    (localLiftA g)ᴴ * (busProj m0 + busProj m1) * localLiftA g = busProj u + busProj j := by
  obtain ⟨hR00, hR01, hR10, hR11⟩ := split_row_formula g hg u j m0 m1 cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1
  rw [Matrix.mul_add, Matrix.add_mul,
    splitA_pullback_single g 0 u j m0 huj cu φ0 ψ0 hφ0 hψ0 hR00 hR01,
    splitA_pullback_single g 1 u j m1 huj cu φ1 ψ1 hφ1 hψ1 hR10 hR11]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  simp only [Matrix.add_apply, Matrix.of_apply, busProj, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases heq : ((a1, b1), x1) = ((a2, b2), x2)
  · obtain ⟨hp, hx⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hx
    by_cases hxu : x1 = u
    · subst x1; fin_cases a1 <;> simp [huj, huj.symm]
    · by_cases hxj : x1 = j
      · subst x1; fin_cases a1 <;> simp [huj, huj.symm]
      · fin_cases a1 <;> simp [hxu, hxj, Ne.symm hxu, Ne.symm hxj]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ x1 ≠ x2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hx
    · simp [heq, hp]
    · have hu1 : ¬ (u = x1 ∧ u = x2) := fun h => hx (h.1.symm.trans h.2)
      have hj1 : ¬ (j = x1 ∧ j = x2) := fun h => hx (h.1.symm.trans h.2)
      simp [heq, hu1, hj1]

/-- **Split-Projector Localization Law 3A (Codex Pullback Identity):**
`2 • (Lᴴ * P_{m0} * L) - P_u - P_j = Z_A ⊗ₖ (Q_u + Q_j)`. -/
theorem splitA_pullback_proj_codex (g : SiteGate B) (hg : g * gᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hGu0 : g (cu, m0) (0, u) = φ0) (hGu1 : g (cu, m1) (1, u) = φ1)
    (hGj0 : g (1 - cu, m0) (0, j) = ψ0) (hGj1 : g (1 - cu, m1) (1, j) = ψ1) :
    (2 : ℂ) • ((localLiftA g)ᴴ * busProj m0 * localLiftA g) - busProj u - busProj j =
      siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
  have hSub := splitA_pullback_proj_sub g hg u j m0 m1 huj cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1
  have hAdd := splitA_pullback_proj_add g hg u j m0 m1 huj cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1
  rw [Matrix.mul_sub, Matrix.sub_mul] at hSub
  rw [Matrix.mul_add, Matrix.add_mul] at hAdd
  rw [sub_sub, ← hSub, ← hAdd]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma splitA_pushforward_single_col (g : SiteGate B)
    (u m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hCol0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hCol1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0) :
    localLiftA g * busProj u * (localLiftA g)ᴴ =
      Matrix.of fun (r c : Whole (Bus B)) =>
        if r = c ∧ r.1.1 = cu ∧ (r.2 = m0 ∨ r.2 = m1) then (1 : ℂ) else 0 := by
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  rw [mul_busProj_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two]
  have hB (t : Qubit) :
      (∑ b : Qubit,
        localLiftA g ((a1, b1), k1) ((t, b), u) * star (localLiftA g ((a2, b2), k2) ((t, b), u))) =
      (if b1 = b2 then g (a1, k1) (t, u) * star (g (a2, k2) (t, u)) else 0) := by
    rw [Finset.sum_eq_single b1]
    · by_cases hb : b1 = b2
      · subst hb; simp
      · simp [hb, Ne.symm hb]
    · intro b _ hbb; simp [Ne.symm hbb]
    · simp
  rw [hB 0, hB 1, hCol0 a1 k1, hCol0 a2 k2, hCol1 a1 k1, hCol1 a2 k2]
  have hφ0' : φ0 * (starRingEnd ℂ) φ0 = 1 := hφ0
  have hφ1' : φ1 * (starRingEnd ℂ) φ1 = 1 := hφ1
  by_cases hb : b1 = b2
  · subst hb
    by_cases h1 : a1 = cu ∧ k1 = m0
    · obtain ⟨ha1, hk1⟩ := h1; subst a1; subst k1
      by_cases h2 : a2 = cu ∧ k2 = m0
      · obtain ⟨ha2, hk2⟩ := h2; subst a2; subst k2
        simp [hm, hφ0']
      · have hNot : ¬ (cu = a2 ∧ m0 = k2) := fun h => h2 ⟨h.1.symm, h.2.symm⟩
        simp [hm, h2, hNot]
    · by_cases h1' : a1 = cu ∧ k1 = m1
      · obtain ⟨ha1, hk1⟩ := h1'; subst a1; subst k1
        by_cases h2' : a2 = cu ∧ k2 = m1
        · obtain ⟨ha2, hk2⟩ := h2'; subst a2; subst k2
          simp [hm.symm, hφ1']
        · have hNot : ¬ (cu = a2 ∧ m1 = k2) := fun h => h2' ⟨h.1.symm, h.2.symm⟩
          simp [hm.symm, h2', hNot]
      · simp only [h1, h1', ↓reduceIte, zero_mul, add_zero]
        symm
        rw [if_neg]
        rintro ⟨_, ha, hk | hk⟩
        · exact h1 ⟨ha, hk⟩
        · exact h1' ⟨ha, hk⟩
  · have hNe : ((a1, b1), k1) ≠ ((a2, b2), k2) := fun h => hb (congrArg (fun z => z.1.2) h)
    simp [hb, hNe]

/-- **Split-Projector Localization Law 4A (Codex Alice Pushforward Difference):**
`L * (P_u - P_j) * Lᴴ = ((-1)^{c_u} • Z_A) ⊗ₖ (Q_{m0} + Q_{m1})`. -/
theorem splitA_pushforward_proj_sub (g : SiteGate B)
    (u j m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    localLiftA g * (busProj u - busProj j) * (localLiftA g)ᴴ =
      ((if cu = 0 then (1 : ℂ) else -1) • siteZA) ⊗ₖ
        (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul,
    splitA_pushforward_single_col g u m0 m1 hm cu φ0 φ1 hφ0 hφ1 hColU0 hColU1,
    splitA_pushforward_single_col g j m0 m1 hm (1 - cu) ψ0 ψ1 hψ0 hψ1 hColJ0 hColJ1]
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.single_apply, siteZA]
  by_cases heq : ((a1, b1), k1) = ((a2, b2), k2)
  · obtain ⟨hp, hk⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hk
    by_cases hk0 : k1 = m0
    · subst k1; fin_cases cu <;> fin_cases a1 <;> simp [hm, hm.symm]
    · by_cases hk1 : k1 = m1
      · subst k1; fin_cases cu <;> fin_cases a1 <;> simp [hm, hm.symm]
      · fin_cases cu <;> fin_cases a1 <;> simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ k1 ≠ k2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hk
    · simp [heq, hp]
    · have hm0' : ¬ (m0 = k1 ∧ m0 = k2) := fun h => hk (h.1.symm.trans h.2)
      have hm1' : ¬ (m1 = k1 ∧ m1 = k2) := fun h => hk (h.1.symm.trans h.2)
      simp [heq, hm0', hm1']

/-- **Split-Projector Localization Law 5A (Alice Pushforward Sum):**
`L * (P_u + P_j) * Lᴴ = P_{m0} + P_{m1}`. -/
theorem splitA_pushforward_proj_add (g : SiteGate B)
    (u j m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, g (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, g (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, g (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, g (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    localLiftA g * (busProj u + busProj j) * (localLiftA g)ᴴ = busProj m0 + busProj m1 := by
  rw [Matrix.mul_add, Matrix.add_mul,
    splitA_pushforward_single_col g u m0 m1 hm cu φ0 φ1 hφ0 hφ1 hColU0 hColU1,
    splitA_pushforward_single_col g j m0 m1 hm (1 - cu) ψ0 ψ1 hψ0 hψ1 hColJ0 hColJ1]
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.add_apply, Matrix.of_apply, busProj, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases heq : ((a1, b1), k1) = ((a2, b2), k2)
  · obtain ⟨hp, hk⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hk
    by_cases hk0 : k1 = m0
    · subst k1; fin_cases cu <;> fin_cases a1 <;> simp [hm, hm.symm]
    · by_cases hk1 : k1 = m1
      · subst k1; fin_cases cu <;> fin_cases a1 <;> simp [hm, hm.symm]
      · fin_cases cu <;> fin_cases a1 <;> simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ k1 ≠ k2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hk
    · simp [heq, hp]
    · have hm0' : ¬ (m0 = k1 ∧ m0 = k2) := fun h => hk (h.1.symm.trans h.2)
      have hm1' : ¬ (m1 = k1 ∧ m1 = k2) := fun h => hk (h.1.symm.trans h.2)
      simp [heq, hm0', hm1']

/-! ### Bob Split-Projector Localization Laws (Symmetric Counterparts) -/

private lemma splitB_pullback_single (h : SiteGate B)
    (t0 : Qubit) (u j m : Bus B) (huj : u ≠ j) (cu : Qubit) (φ ψ : ℂ)
    (hφ : φ * star φ = 1) (hψ : ψ * star ψ = 1)
    (hR0 : ∀ x, h (cu, m) x = if x = (t0, u) then φ else 0)
    (hR1 : ∀ x, h (1 - cu, m) x = if x = (t0, j) then ψ else 0) :
    (localLiftB h)ᴴ * busProj m * localLiftB h =
      Matrix.of fun (r c : Whole (Bus B)) =>
        if r = c ∧ r.1.2 = t0 ∧ (r.2 = u ∨ r.2 = j) then (1 : ℂ) else 0 := by
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  rw [mul_busProj_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm]
  have hPair : ∀ f : Qubit → ℂ, ∑ b : Qubit, f b = f cu + f (1 - cu) := by
    intro f; fin_cases cu <;> simp [Fin.sum_univ_two, add_comm]
  rw [hPair]
  have hA (b : Qubit) :
      (∑ a : Qubit,
        star (localLiftB h ((a, b), m) ((a1, b1), x1)) * localLiftB h ((a, b), m) ((a2, b2), x2)) =
      (if a1 = a2 then star (h (b, m) (b1, x1)) * h (b, m) (b2, x2) else 0) := by
    rw [Finset.sum_eq_single a1]
    · by_cases ha : a1 = a2
      · subst ha; simp
      · simp [ha]
    · intro a _ haa; simp [haa]
    · simp
  rw [hA cu, hA (1 - cu), hR0 (b1, x1), hR0 (b2, x2), hR1 (b1, x1), hR1 (b2, x2)]
  have hφ' := conj_mul_self_eq_one hφ
  have hψ' := conj_mul_self_eq_one hψ
  by_cases ha : a1 = a2
  · subst ha
    by_cases h1 : b1 = t0 ∧ x1 = u
    · obtain ⟨hb1, hx1⟩ := h1; subst b1; subst x1
      by_cases h2 : b2 = t0 ∧ x2 = u
      · obtain ⟨hb2, hx2⟩ := h2; subst b2; subst x2
        simp [huj, hφ']
      · have hNot : ¬ (t0 = b2 ∧ u = x2) := fun he => h2 ⟨he.1.symm, he.2.symm⟩
        simp [huj, h2, hNot]
    · by_cases h1' : b1 = t0 ∧ x1 = j
      · obtain ⟨hb1, hx1⟩ := h1'; subst b1; subst x1
        by_cases h2' : b2 = t0 ∧ x2 = j
        · obtain ⟨hb2, hx2⟩ := h2'; subst b2; subst x2
          simp [huj.symm, hψ']
        · have hNot : ¬ (t0 = b2 ∧ j = x2) := fun he => h2' ⟨he.1.symm, he.2.symm⟩
          simp [huj.symm, h2', hNot]
      · simp only [Prod.mk.injEq, h1, h1', ↓reduceIte, star_zero, zero_mul, add_zero]
        symm
        rw [if_neg]
        rintro ⟨_, hb, hx | hx⟩
        · exact h1 ⟨hb, hx⟩
        · exact h1' ⟨hb, hx⟩
  · have hNe : ((a1, b1), x1) ≠ ((a2, b2), x2) := fun he => ha (congrArg (fun z => z.1.1) he)
    simp [ha, hNe]

/-- **Split-Projector Localization Law 1B (Bob Pullback Difference):**
`Lᴴ * (P_{m0} - P_{m1}) * L = Z_B ⊗ₖ (Q_u + Q_j)`. -/
theorem splitB_pullback_proj_sub (h : SiteGate B) (hh : h * hᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1) :
    (localLiftB h)ᴴ * (busProj m0 - busProj m1) * localLiftB h =
      siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
  obtain ⟨hR00, hR01, hR10, hR11⟩ := split_row_formula h hh u j m0 m1 cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1
  rw [Matrix.mul_sub, Matrix.sub_mul,
    splitB_pullback_single h 0 u j m0 huj cu φ0 ψ0 hφ0 hψ0 hR00 hR01,
    splitB_pullback_single h 1 u j m1 huj cu φ1 ψ1 hφ1 hψ1 hR10 hR11]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.add_apply,
    Matrix.single_apply, siteZB]
  by_cases heq : ((a1, b1), x1) = ((a2, b2), x2)
  · obtain ⟨hp, hx⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hx
    by_cases hxu : x1 = u
    · subst x1; fin_cases b1 <;> simp [huj, huj.symm]
    · by_cases hxj : x1 = j
      · subst x1; fin_cases b1 <;> simp [huj, huj.symm]
      · fin_cases b1 <;> simp [hxu, hxj, Ne.symm hxu, Ne.symm hxj]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ x1 ≠ x2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hx
    · simp [heq, hp]
    · have hu1 : ¬ (u = x1 ∧ u = x2) := fun he => hx (he.1.symm.trans he.2)
      have hj1 : ¬ (j = x1 ∧ j = x2) := fun he => hx (he.1.symm.trans he.2)
      simp [heq, hu1, hj1]

/-- **Split-Projector Localization Law 2B (Bob Pullback Sum):**
`Lᴴ * (P_{m0} + P_{m1}) * L = P_u + P_j`. -/
theorem splitB_pullback_proj_add (h : SiteGate B) (hh : h * hᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1) :
    (localLiftB h)ᴴ * (busProj m0 + busProj m1) * localLiftB h = busProj u + busProj j := by
  obtain ⟨hR00, hR01, hR10, hR11⟩ := split_row_formula h hh u j m0 m1 cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1
  rw [Matrix.mul_add, Matrix.add_mul,
    splitB_pullback_single h 0 u j m0 huj cu φ0 ψ0 hφ0 hψ0 hR00 hR01,
    splitB_pullback_single h 1 u j m1 huj cu φ1 ψ1 hφ1 hψ1 hR10 hR11]
  ext ⟨⟨a1, b1⟩, x1⟩ ⟨⟨a2, b2⟩, x2⟩
  simp only [Matrix.add_apply, Matrix.of_apply, busProj, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases heq : ((a1, b1), x1) = ((a2, b2), x2)
  · obtain ⟨hp, hx⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hx
    by_cases hxu : x1 = u
    · subst x1; fin_cases b1 <;> simp [huj, huj.symm]
    · by_cases hxj : x1 = j
      · subst x1; fin_cases b1 <;> simp [huj, huj.symm]
      · fin_cases b1 <;> simp [hxu, hxj, Ne.symm hxu, Ne.symm hxj]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ x1 ≠ x2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hx
    · simp [heq, hp]
    · have hu1 : ¬ (u = x1 ∧ u = x2) := fun he => hx (he.1.symm.trans he.2)
      have hj1 : ¬ (j = x1 ∧ j = x2) := fun he => hx (he.1.symm.trans he.2)
      simp [heq, hu1, hj1]

/-- **Split-Projector Localization Law 3B (Codex Bob Pullback Identity):**
`2 • (Lᴴ * P_{m0} * L) - P_u - P_j = Z_B ⊗ₖ (Q_u + Q_j)`. -/
theorem splitB_pullback_proj_codex (h : SiteGate B) (hh : h * hᴴ = 1)
    (u j m0 m1 : Bus B) (huj : u ≠ j) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hHu0 : h (cu, m0) (0, u) = φ0) (hHu1 : h (cu, m1) (1, u) = φ1)
    (hHj0 : h (1 - cu, m0) (0, j) = ψ0) (hHj1 : h (1 - cu, m1) (1, j) = ψ1) :
    (2 : ℂ) • ((localLiftB h)ᴴ * busProj m0 * localLiftB h) - busProj u - busProj j =
      siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ)) := by
  have hSub := splitB_pullback_proj_sub h hh u j m0 m1 huj cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1
  have hAdd := splitB_pullback_proj_add h hh u j m0 m1 huj cu φ0 φ1 ψ0 ψ1
    hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1
  rw [Matrix.mul_sub, Matrix.sub_mul] at hSub
  rw [Matrix.mul_add, Matrix.add_mul] at hAdd
  rw [sub_sub, ← hSub, ← hAdd]
  ext r c
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

private lemma splitB_pushforward_single_col (h : SiteGate B)
    (u m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hCol0 : ∀ b m, h (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hCol1 : ∀ b m, h (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0) :
    localLiftB h * busProj u * (localLiftB h)ᴴ =
      Matrix.of fun (r c : Whole (Bus B)) =>
        if r = c ∧ r.1.2 = cu ∧ (r.2 = m0 ∨ r.2 = m1) then (1 : ℂ) else 0 := by
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  rw [mul_busProj_mul]
  simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Finset.sum_comm, Fin.sum_univ_two]
  have hA (t : Qubit) :
      (∑ a : Qubit,
        localLiftB h ((a1, b1), k1) ((a, t), u) * star (localLiftB h ((a2, b2), k2) ((a, t), u))) =
      (if a1 = a2 then h (b1, k1) (t, u) * star (h (b2, k2) (t, u)) else 0) := by
    rw [Finset.sum_eq_single a1]
    · by_cases ha : a1 = a2
      · subst ha; simp
      · simp [ha, Ne.symm ha]
    · intro a _ haa; simp [Ne.symm haa]
    · simp
  rw [hA 0, hA 1, hCol0 b1 k1, hCol0 b2 k2, hCol1 b1 k1, hCol1 b2 k2]
  have hφ0' : φ0 * (starRingEnd ℂ) φ0 = 1 := hφ0
  have hφ1' : φ1 * (starRingEnd ℂ) φ1 = 1 := hφ1
  by_cases ha : a1 = a2
  · subst ha
    by_cases h1 : b1 = cu ∧ k1 = m0
    · obtain ⟨hb1, hk1⟩ := h1; subst b1; subst k1
      by_cases h2 : b2 = cu ∧ k2 = m0
      · obtain ⟨hb2, hk2⟩ := h2; subst b2; subst k2
        simp [hm, hφ0']
      · have hNot : ¬ (cu = b2 ∧ m0 = k2) := fun he => h2 ⟨he.1.symm, he.2.symm⟩
        simp [hm, h2, hNot]
    · by_cases h1' : b1 = cu ∧ k1 = m1
      · obtain ⟨hb1, hk1⟩ := h1'; subst b1; subst k1
        by_cases h2' : b2 = cu ∧ k2 = m1
        · obtain ⟨hb2, hk2⟩ := h2'; subst b2; subst k2
          simp [hm.symm, hφ1']
        · have hNot : ¬ (cu = b2 ∧ m1 = k2) := fun he => h2' ⟨he.1.symm, he.2.symm⟩
          simp [hm.symm, h2', hNot]
      · simp only [h1, h1', ↓reduceIte, zero_mul, add_zero]
        symm
        rw [if_neg]
        rintro ⟨_, hb, hk | hk⟩
        · exact h1 ⟨hb, hk⟩
        · exact h1' ⟨hb, hk⟩
  · have hNe : ((a1, b1), k1) ≠ ((a2, b2), k2) := fun he => ha (congrArg (fun z => z.1.1) he)
    simp [ha, hNe]

/-- **Split-Projector Localization Law 4B (Codex Bob Pushforward Difference):**
`L * (P_u - P_j) * Lᴴ = ((-1)^{c_u} • Z_B) ⊗ₖ (Q_{m0} + Q_{m1})`. -/
theorem splitB_pushforward_proj_sub (h : SiteGate B)
    (u j m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, h (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, h (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, h (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, h (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    localLiftB h * (busProj u - busProj j) * (localLiftB h)ᴴ =
      ((if cu = 0 then (1 : ℂ) else -1) • siteZB) ⊗ₖ
        (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
  rw [Matrix.mul_sub, Matrix.sub_mul,
    splitB_pushforward_single_col h u m0 m1 hm cu φ0 φ1 hφ0 hφ1 hColU0 hColU1,
    splitB_pushforward_single_col h j m0 m1 hm (1 - cu) ψ0 ψ1 hψ0 hψ1 hColJ0 hColJ1]
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.sub_apply, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.add_apply, Matrix.single_apply, siteZB]
  by_cases heq : ((a1, b1), k1) = ((a2, b2), k2)
  · obtain ⟨hp, hk⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hk
    by_cases hk0 : k1 = m0
    · subst k1; fin_cases cu <;> fin_cases b1 <;> simp [hm, hm.symm]
    · by_cases hk1 : k1 = m1
      · subst k1; fin_cases cu <;> fin_cases b1 <;> simp [hm, hm.symm]
      · fin_cases cu <;> fin_cases b1 <;> simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ k1 ≠ k2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hk
    · simp [heq, hp]
    · have hm0' : ¬ (m0 = k1 ∧ m0 = k2) := fun he => hk (he.1.symm.trans he.2)
      have hm1' : ¬ (m1 = k1 ∧ m1 = k2) := fun he => hk (he.1.symm.trans he.2)
      simp [heq, hm0', hm1']

/-- **Split-Projector Localization Law 5B (Bob Pushforward Sum):**
`L * (P_u + P_j) * Lᴴ = P_{m0} + P_{m1}`. -/
theorem splitB_pushforward_proj_add (h : SiteGate B)
    (u j m0 m1 : Bus B) (hm : m0 ≠ m1) (cu : Qubit) (φ0 φ1 ψ0 ψ1 : ℂ)
    (hφ0 : φ0 * star φ0 = 1) (hφ1 : φ1 * star φ1 = 1)
    (hψ0 : ψ0 * star ψ0 = 1) (hψ1 : ψ1 * star ψ1 = 1)
    (hColU0 : ∀ b m, h (b, m) (0, u) = if b = cu ∧ m = m0 then φ0 else 0)
    (hColU1 : ∀ b m, h (b, m) (1, u) = if b = cu ∧ m = m1 then φ1 else 0)
    (hColJ0 : ∀ b m, h (b, m) (0, j) = if b = 1 - cu ∧ m = m0 then ψ0 else 0)
    (hColJ1 : ∀ b m, h (b, m) (1, j) = if b = 1 - cu ∧ m = m1 then ψ1 else 0) :
    localLiftB h * (busProj u + busProj j) * (localLiftB h)ᴴ = busProj m0 + busProj m1 := by
  rw [Matrix.mul_add, Matrix.add_mul,
    splitB_pushforward_single_col h u m0 m1 hm cu φ0 φ1 hφ0 hφ1 hColU0 hColU1,
    splitB_pushforward_single_col h j m0 m1 hm (1 - cu) ψ0 ψ1 hψ0 hψ1 hColJ0 hColJ1]
  ext ⟨⟨a1, b1⟩, k1⟩ ⟨⟨a2, b2⟩, k2⟩
  simp only [Matrix.add_apply, Matrix.of_apply, busProj, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.single_apply]
  by_cases heq : ((a1, b1), k1) = ((a2, b2), k2)
  · obtain ⟨hp, hk⟩ := Prod.mk.inj heq
    obtain ⟨ha, hb⟩ := Prod.mk.inj hp
    subst ha; subst hb; subst hk
    by_cases hk0 : k1 = m0
    · subst k1; fin_cases cu <;> fin_cases b1 <;> simp [hm, hm.symm]
    · by_cases hk1 : k1 = m1
      · subst k1; fin_cases cu <;> fin_cases b1 <;> simp [hm, hm.symm]
      · fin_cases cu <;> fin_cases b1 <;> simp [hk0, hk1, Ne.symm hk0, Ne.symm hk1]
  · have hNePair : (a1, b1) ≠ (a2, b2) ∨ k1 ≠ k2 := by
      by_contra hAll; push_neg at hAll; exact heq (Prod.ext hAll.1 hAll.2)
    rcases hNePair with hp | hk
    · simp [heq, hp]
    · have hm0' : ¬ (m0 = k1 ∧ m0 = k2) := fun he => hk (he.1.symm.trans he.2)
      have hm1' : ¬ (m1 = k1 ∧ m1 = k2) := fun he => hk (he.1.symm.trans he.2)
      simp [heq, hm0', hm1']

/-! ## Section 2: Exact Signed-Packet Observable Span & Strict-Kernel Admission Closure -/

/-- Complex linear span of all native matter seeds `A ⊗ₖ 1` and individual population
projectors `busProj k = 1 ⊗ₖ |k⟩⟨k|`, closed under Heisenberg conjugation `O ↦ Wᴴ * O * W`
by every admitted gate `W ∈ ctx.G` (including all literal letters, `D`, `T`, and their adjoints). -/
inductive InSignedPacketSpan [Nonempty B] (ctx : QuantumContext B) : Gate B → Prop
  | matter (A : PMat) : InSignedPacketSpan ctx (A ⊗ₖ (1 : CMatrix (Bus B) (Bus B)))
  | pop (k : Bus B) : InSignedPacketSpan ctx (busProj k)
  | add {O₁ O₂ : Gate B} :
      InSignedPacketSpan ctx O₁ → InSignedPacketSpan ctx O₂ → InSignedPacketSpan ctx (O₁ + O₂)
  | smul (c : ℂ) {O : Gate B} :
      InSignedPacketSpan ctx O → InSignedPacketSpan ctx (c • O)
  | conj {U O : Gate B} (hU : U ∈ ctx.G) :
      InSignedPacketSpan ctx O → InSignedPacketSpan ctx (Uᴴ * O * U)

lemma InSignedPacketSpan.sub [Nonempty B] {ctx : QuantumContext B} {O₁ O₂ : Gate B}
    (h₁ : InSignedPacketSpan ctx O₁) (h₂ : InSignedPacketSpan ctx O₂) :
    InSignedPacketSpan ctx (O₁ - O₂) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ O₂]
  exact h₁.add (h₂.smul (-1))

lemma InSignedPacketSpan.conj_adj [Nonempty B] {ctx : QuantumContext B} {U O : Gate B}
    (hU : U ∈ ctx.G) (hO : InSignedPacketSpan ctx O) :
    InSignedPacketSpan ctx (U * O * Uᴴ) := by
  have h := InSignedPacketSpan.conj (ctx.hG_adj U hU) hO
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- **Unconditional All-Bus Signed-Packet Admission Law:**
Every observable `O ∈ InSignedPacketSpan ctx` satisfies `∀ W ∈ ctx.G`, `Wᴴ * O * W`
annihilates the entire strict shadow kernel; in particular `compressedObservable ω O`
annihilates `InQuantumShadowKernel ctx.ω.matrix ctx.T`. -/
theorem inSignedPacketSpan_compressedObservable_ann [Nonempty B] (ctx : QuantumContext B)
    (O : Gate B) (hO : InSignedPacketSpan ctx O) :
    ∀ W ∈ ctx.G, ∀ X : CMatrix (Bus B) (Bus B),
      InQuantumShadowKernel ctx.ω.matrix ctx.T X →
      (compressedObservable ctx.ω.matrix (Wᴴ * O * W) * X).trace = 0 := by
  induction hO with
  | matter A =>
    intro W hW X hX
    have h0 := wordObservable_ann ctx W hW A 0 X hX
    have hZ : (1 : PMat) ⊗ₖ Matrix.diagonal (0 : Bus B → ℂ) = 0 := by
      ext ⟨x, y⟩ ⟨z, w⟩; simp [Matrix.kroneckerMap_apply]
    rw [hZ, add_zero] at h0
    exact h0
  | pop k =>
    intro W hW X hX
    have hRead := (ctx.hAnn W hW X hX).2 k
    change (wordObservable ctx.ω.matrix W (busProj k) * X).trace = 0
    rw [busProj, wordObservable_population]
    exact hRead
  | add _ _ ih₁ ih₂ =>
    intro W hW X hX
    rw [compressedObservable_trace, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, Matrix.trace_add]
    rw [← compressedObservable_trace, ← compressedObservable_trace, ih₁ W hW X hX, ih₂ W hW X hX,
      add_zero]
  | smul c _ ih =>
    intro W hW X hX
    rw [compressedObservable_trace, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.trace_smul]
    rw [← compressedObservable_trace, ih W hW X hX, smul_zero]
  | @conj U O₀ hU _ ih =>
    intro W hW X hX
    have hUW : U * W ∈ ctx.G := ctx.hG_mul U hU W hW
    have hEq : Wᴴ * (Uᴴ * O₀ * U) * W = (U * W)ᴴ * O₀ * (U * W) := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq]
    exact ih (U * W) hUW X hX

/-- **Strict-B2 Membership for the Full Signed-Packet Observable Span:**
Every `O ∈ InSignedPacketSpan ctx` compresses into `InStrictB2L H`. -/
theorem inSignedPacketSpan_inStrictB2L [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (O : Gate B) (hO : InSignedPacketSpan ctx O) :
    InStrictB2L H (compressedObservable ctx.ω.matrix O) := by
  apply mem_L_complex_of_ann_kern H hDiag hNe
  intro X hXd hXt
  have h1 : (1 : Gate B) ∈ ctx.G := by
    have h := ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ ctx.hT_mem
    rwa [(ctx.hG_unit _ ctx.hT_mem).1] at h
  have hAnn := inSignedPacketSpan_compressedObservable_ann ctx O hO 1 h1 X ((hKern X).mpr ⟨hXd, hXt⟩)
  simpa using hAnn

/-- **Exact Localized Split-Pair Observables in `InSignedPacketSpan` (Alice, Directly from `IsR3SplitOrLocal`):**
For any legal Alice split letter `localLiftA g ∈ ctx.G` with `IsR3SplitOrLocal g Splus` and
any `u ∈ Splus`, BOTH `Z_A ⊗ₖ (Q_u + Q_j)` AND `Z_A ⊗ₖ (Q_{m0} + Q_{m1})` lie in `InSignedPacketSpan ctx`! -/
theorem splitA_localized_Z_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    (g : SiteGate B) (hgG : localLiftA g ∈ ctx.G) (Splus : Set (Bus B))
    (hS : IsR3SplitOrLocal g Splus) (u : Bus B) (hu : u ∈ Splus) :
    ∃ (j m0 m1 : Bus B), j ≠ u ∧ j ∈ Splus ∧ m0 ≠ m1 ∧
      InSignedPacketSpan ctx (siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) ∧
      InSignedPacketSpan ctx (siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
  have hgUnit : g * gᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hgG).1)
  obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, hjS, hm, hφ0, hφ1, hψ0, hψ1, _,
    hColU0, hColU1, hColJ0, hColJ1⟩ := hS.2 u hu
  have hGu0 : g (cu, m0) (0, u) = φ0 := by simpa using hColU0 cu m0
  have hGu1 : g (cu, m1) (1, u) = φ1 := by simpa using hColU1 cu m1
  have hGj0 : g (1 - cu, m0) (0, j) = ψ0 := by simpa using hColJ0 (1 - cu) m0
  have hGj1 : g (1 - cu, m1) (1, j) = ψ1 := by simpa using hColJ1 (1 - cu) m1
  have hIn : InSignedPacketSpan ctx (siteZA ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) := by
    rw [← splitA_pullback_proj_sub g hgUnit u j m0 m1 hju.symm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hGu0 hGu1 hGj0 hGj1]
    exact InSignedPacketSpan.conj hgG ((InSignedPacketSpan.pop m0).sub (InSignedPacketSpan.pop m1))
  have hOutSigned :
      InSignedPacketSpan ctx
        (((if cu = 0 then (1 : ℂ) else -1) • siteZA) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    rw [← splitA_pushforward_proj_sub g u j m0 m1 hm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hColU0 hColU1 hColJ0 hColJ1]
    exact InSignedPacketSpan.conj_adj hgG ((InSignedPacketSpan.pop u).sub (InSignedPacketSpan.pop j))
  have hOut : InSignedPacketSpan ctx (siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    by_cases hcu : cu = 0
    · simpa [hcu] using hOutSigned
    · have hNeg := hOutSigned.smul (-1 : ℂ)
      have hEq : (-1 : ℂ) • (((if cu = 0 then (1 : ℂ) else -1) • siteZA) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) =
          siteZA ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
        ext r c; simp [hcu, Matrix.kroneckerMap_apply]
      rw [hEq] at hNeg
      exact hNeg
  exact ⟨j, m0, m1, hju, hjS, hm, hIn, hOut⟩

/-- **Exact Localized Split-Pair Observables in `InSignedPacketSpan` (Bob, Directly from `IsR3SplitOrLocal`):** -/
theorem splitB_localized_Z_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    (h : SiteGate B) (hhG : localLiftB h ∈ ctx.G) (Splus : Set (Bus B))
    (hS : IsR3SplitOrLocal h Splus) (u : Bus B) (hu : u ∈ Splus) :
    ∃ (j m0 m1 : Bus B), j ≠ u ∧ j ∈ Splus ∧ m0 ≠ m1 ∧
      InSignedPacketSpan ctx (siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) ∧
      InSignedPacketSpan ctx (siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
  have hhUnit : h * hᴴ = 1 := by
    have hL : (localLiftB h)ᴴ * localLiftB h = 1 := (ctx.hG_unit _ hhG).1
    have hLeft : hᴴ * h = 1 := by
      ext ⟨b1, m1⟩ ⟨b2, m2⟩
      have he := congrFun (congrFun hL ((0, b1), m1)) ((0, b2), m2)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at he ⊢
      rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B),
          Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] at he
      simp only [localLiftB_apply, ↓reduceIte, one_ne_zero, star_zero, zero_mul, Finset.sum_const_zero,
        add_zero] at he
      rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Bus B)]
      simpa using he
    exact mul_eq_one_comm.mp hLeft
  obtain ⟨j, cu, m0, m1, φ0, φ1, ψ0, ψ1, hju, hjS, hm, hφ0, hφ1, hψ0, hψ1, _,
    hColU0, hColU1, hColJ0, hColJ1⟩ := hS.2 u hu
  have hHu0 : h (cu, m0) (0, u) = φ0 := by simpa using hColU0 cu m0
  have hHu1 : h (cu, m1) (1, u) = φ1 := by simpa using hColU1 cu m1
  have hHj0 : h (1 - cu, m0) (0, j) = ψ0 := by simpa using hColJ0 (1 - cu) m0
  have hHj1 : h (1 - cu, m1) (1, j) = ψ1 := by simpa using hColJ1 (1 - cu) m1
  have hIn : InSignedPacketSpan ctx (siteZB ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))) := by
    rw [← splitB_pullback_proj_sub h hhUnit u j m0 m1 hju.symm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hHu0 hHu1 hHj0 hHj1]
    exact InSignedPacketSpan.conj hhG ((InSignedPacketSpan.pop m0).sub (InSignedPacketSpan.pop m1))
  have hOutSigned :
      InSignedPacketSpan ctx
        (((if cu = 0 then (1 : ℂ) else -1) • siteZB) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    rw [← splitB_pushforward_proj_sub h u j m0 m1 hm cu φ0 φ1 ψ0 ψ1
      hφ0 hφ1 hψ0 hψ1 hColU0 hColU1 hColJ0 hColJ1]
    exact InSignedPacketSpan.conj_adj hhG ((InSignedPacketSpan.pop u).sub (InSignedPacketSpan.pop j))
  have hOut : InSignedPacketSpan ctx (siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) := by
    by_cases hcu : cu = 0
    · simpa [hcu] using hOutSigned
    · have hNeg := hOutSigned.smul (-1 : ℂ)
      have hEq : (-1 : ℂ) • (((if cu = 0 then (1 : ℂ) else -1) • siteZB) ⊗ₖ
          (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ))) =
          siteZB ⊗ₖ (Matrix.single m0 m0 (1 : ℂ) + Matrix.single m1 m1 (1 : ℂ)) := by
        ext r c; simp [hcu, Matrix.kroneckerMap_apply]
      rw [hEq] at hNeg
      exact hNeg
  exact ⟨j, m0, m1, hju, hjS, hm, hIn, hOut⟩

/-- **1-Step Singleton Localization via a Bus-Diagonal Control Gate:**
If `A ⊗ₖ (Q_u + Q_j) ∈ InSignedPacketSpan ctx` and a bus-diagonal gate `C ∈ ctx.G` acts as
`U` on label `u` and as `1` on label `j` (`u ≠ j`), then `(Uᴴ * A * U - A) ⊗ₖ Q_u ∈ InSignedPacketSpan ctx`! -/
theorem busDiag_control_singleton_diff_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    (A : PMat) (u j : Bus B) (huj : u ≠ j)
    (hPair : InSignedPacketSpan ctx (A ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))))
    (C : Gate B) (hCG : C ∈ ctx.G)
    (hDiag : ∀ x y, x ≠ y → columnBlock C x y = 0)
    (U : PMat) (hCu : columnBlock C u u = U) (hCj : columnBlock C j j = 1) :
    InSignedPacketSpan ctx ((Uᴴ * A * U - A) ⊗ₖ Matrix.single u u (1 : ℂ)) := by
  let O : Gate B := A ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single j j (1 : ℂ))
  have hConj : InSignedPacketSpan ctx (Cᴴ * O * C - O) := (InSignedPacketSpan.conj hCG hPair).sub hPair
  have hEq : Cᴴ * O * C - O = (Uᴴ * A * U - A) ⊗ₖ Matrix.single u u (1 : ℂ) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    have hBlk : columnBlock (Cᴴ * O * C) x y =
        (columnBlock C x x)ᴴ * columnBlock O x y * columnBlock C y y := by
      simpa using word_pullback_diagonal_insert 1 C O hDiag x y
    change (columnBlock (Cᴴ * O * C) x y) p q - O (p, x) (q, y) =
      ((Uᴴ * A * U - A) ⊗ₖ Matrix.single u u (1 : ℂ)) (p, x) (q, y)
    rw [hBlk]
    by_cases hxu : x = u ∧ y = u
    · obtain ⟨hx, hy⟩ := hxu; subst x; subst y
      have hMid : columnBlock O u u = A := by
        ext r s; simp [O, columnBlock, Matrix.kroneckerMap_apply, huj.symm]
      rw [hCu, hMid]
      simp [O, Matrix.kroneckerMap_apply, huj.symm]
    · by_cases hxj : x = j ∧ y = j
      · obtain ⟨hx, hy⟩ := hxj; subst x; subst y
        have hMid : columnBlock O j j = A := by
          ext r s; simp [O, columnBlock, Matrix.kroneckerMap_apply, huj]
        rw [hCj, hMid]
        simp [O, Matrix.kroneckerMap_apply, huj]
      · have h1 : ¬ (u = x ∧ u = y) := fun h => hxu ⟨h.1.symm, h.2.symm⟩
        have h2 : ¬ (j = x ∧ j = y) := fun h => hxj ⟨h.1.symm, h.2.symm⟩
        have hMid0 : columnBlock O x y = 0 := by
          ext r s; simp [O, columnBlock, Matrix.kroneckerMap_apply, h1, h2]
        rw [hMid0, Matrix.mul_zero, Matrix.zero_mul, Matrix.zero_apply]
        simp [O, Matrix.kroneckerMap_apply, h1, h2]
  rwa [hEq] at hConj

/-- **Strict-Kernel Defect Return from ANY Element of `InSignedPacketSpan ctx`:** -/
theorem r3_3B3_no_terminal_of_signedPacketSpan_defect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (O : Gate B) (hO : InSignedPacketSpan ctx O)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (hDef :
      H r₀ s₀ * compressedObservable ctx.ω.matrix O i j -
        H i j * compressedObservable ctx.ω.matrix O r₀ s₀ ≠ 0) :
    False := by
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  have h1 : (1 : Gate B) ∈ ctx.G := by
    have h := ctx.hG_mul _ (ctx.hG_adj _ ctx.hT_mem) _ ctx.hT_mem
    rwa [(ctx.hG_unit _ ctx.hT_mem).1] at h
  apply hDef
  exact (strict_defects_iff_ann (compressedObservable ctx.ω.matrix O) H r₀ s₀ hrs hPivot).mpr
    (fun X hd ht => by
      simpa using inSignedPacketSpan_compressedObservable_ann ctx O hO 1 h1 X ((hKern X).mpr ⟨hd, ht⟩))
    i j hij

/-! ## Section 3: Uniform Odd-Cycle vs. Bipartite Split-Pair Graph Elimination -/

/-- A walk of length `d` in the accessible unsigned pair-sum graph for matter factor `A`:
every consecutive step `(v_t, v_{t+1})` satisfies `A ⊗ₖ (Q_{v_t} + Q_{v_{t+1}}) ∈ InSignedPacketSpan ctx`. -/
inductive PairSumWalk [Nonempty B] (ctx : QuantumContext B) (A : PMat) :
    ℕ → Bus B → Bus B → Prop
  | refl (v : Bus B) : PairSumWalk ctx A 0 v v
  | step {d : ℕ} {u v w : Bus B} :
      InSignedPacketSpan ctx (A ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single v v (1 : ℂ))) →
      PairSumWalk ctx A d v w →
      PairSumWalk ctx A (d + 1) u w

/-- **Bipartite / Alternating Walk Law (Arbitrary Finite `B`):**
Along any walk of length `d` from `u` to `w` in the accessible pair-sum graph,
`A ⊗ₖ (Q_u - (-1)^d • Q_w) ∈ InSignedPacketSpan ctx`! -/
theorem pairSumWalk_alt_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B) (A : PMat)
    {d : ℕ} {u w : Bus B} (hw : PairSumWalk ctx A d u w) :
    InSignedPacketSpan ctx
      (A ⊗ₖ (Matrix.single u u (1 : ℂ) - ((-1 : ℂ) ^ d) • Matrix.single w w (1 : ℂ))) := by
  induction hw with
  | refl v =>
    have hZero : A ⊗ₖ (Matrix.single v v (1 : ℂ) - ((-1 : ℂ) ^ 0) • Matrix.single v v (1 : ℂ)) = 0 := by
      simp
    rw [hZero]
    have h0 := (InSignedPacketSpan.matter (ctx := ctx) (0 : PMat)).smul 0
    simpa using h0
  | @step d u v w hEdge _ ih =>
    have hComb := hEdge.sub ih
    have hEq :
        A ⊗ₖ (Matrix.single u u (1 : ℂ) + Matrix.single v v (1 : ℂ)) -
          A ⊗ₖ (Matrix.single v v (1 : ℂ) - ((-1 : ℂ) ^ d) • Matrix.single w w (1 : ℂ)) =
        A ⊗ₖ (Matrix.single u u (1 : ℂ) - ((-1 : ℂ) ^ (d + 1)) • Matrix.single w w (1 : ℂ)) := by
      ext ⟨p, x⟩ ⟨q, y⟩
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.kroneckerMap_apply, pow_succ]
      ring
    rwa [hEq] at hComb

/-- **Odd-Cycle Singleton Localization Law (Arbitrary Finite `B`):**
If a vertex `v₀` lies on a closed walk of odd length `2k + 1` in the accessible pair-sum graph,
then the **exact singleton** `A ⊗ₖ Q_{v₀}` lies in `InSignedPacketSpan ctx`! -/
theorem oddCycle_singleton_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B) (A : PMat)
    (k : ℕ) (v₀ : Bus B) (hCycle : PairSumWalk ctx A (2 * k + 1) v₀ v₀) :
    InSignedPacketSpan ctx (A ⊗ₖ Matrix.single v₀ v₀ (1 : ℂ)) := by
  have hAlt := pairSumWalk_alt_in_signedPacketSpan ctx A hCycle
  have hScaled := hAlt.smul ((2 : ℂ)⁻¹)
  have hOdd : (-1 : ℂ) ^ (2 * k + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  have hEq : (2 : ℂ)⁻¹ •
      (A ⊗ₖ (Matrix.single v₀ v₀ (1 : ℂ) - ((-1 : ℂ) ^ (2 * k + 1)) • Matrix.single v₀ v₀ (1 : ℂ))) =
      A ⊗ₖ Matrix.single v₀ v₀ (1 : ℂ) := by
    rw [hOdd]
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.kroneckerMap_apply, Matrix.sub_apply]
    ring
  rwa [hEq] at hScaled

/-- **Component-Wide Singleton Propagation from an Odd Cycle:**
If `v₀` lies on an odd closed walk and `w` is reachable from `v₀` by any walk of length `d`,
then the **exact singleton** `A ⊗ₖ Q_w` lies in `InSignedPacketSpan ctx`! -/
theorem component_singleton_of_oddCycle_in_signedPacketSpan [Nonempty B] (ctx : QuantumContext B)
    (A : PMat) (k d : ℕ) (v₀ w : Bus B)
    (hCycle : PairSumWalk ctx A (2 * k + 1) v₀ v₀)
    (hPath : PairSumWalk ctx A d v₀ w) :
    InSignedPacketSpan ctx (A ⊗ₖ Matrix.single w w (1 : ℂ)) := by
  have hSing := oddCycle_singleton_in_signedPacketSpan ctx A k v₀ hCycle
  have hAlt := pairSumWalk_alt_in_signedPacketSpan ctx A hPath
  have hDiff := (hSing.sub hAlt).smul ((-1 : ℂ) ^ d)
  have hSq : (-1 : ℂ) ^ d * (-1 : ℂ) ^ d = 1 := by
    rw [← mul_pow]; norm_num
  have hEq : (-1 : ℂ) ^ d •
      (A ⊗ₖ Matrix.single v₀ v₀ (1 : ℂ) -
        A ⊗ₖ (Matrix.single v₀ v₀ (1 : ℂ) - ((-1 : ℂ) ^ d) • Matrix.single w w (1 : ℂ))) =
      A ⊗ₖ Matrix.single w w (1 : ℂ) := by
    ext ⟨p, x⟩ ⟨q, y⟩
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.kroneckerMap_apply]
    calc
      (-1 : ℂ) ^ d * (A p q * Matrix.single v₀ v₀ 1 x y -
          A p q * (Matrix.single v₀ v₀ 1 x y - (-1) ^ d * Matrix.single w w 1 x y))
          = ((-1 : ℂ) ^ d * (-1 : ℂ) ^ d) * (A p q * Matrix.single w w 1 x y) := by ring
      _ = A p q * Matrix.single w w 1 x y := by rw [hSq, one_mul]
  rwa [hEq] at hDiff

/-! ## Section 4: `T * l^{±1}` / `l^{±1} * T` Contradiction & Pure Bus-Permutation `H`-Rigidity -/

/-- Any population or full-sum matter strict-kernel defect on `T * l`, `T * lᴴ`, `l * T`,
or `lᴴ * T` for any literal letter `l ∈ w` yields `False` immediately! -/
theorem r3_3B3_no_terminal_of_Tl_or_Tladj_defect [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (l : LocalLetter B) (hl : l ∈ w)
    (W : Gate B)
    (hW : W = ctx.T * l.toMatrix ∨ W = ctx.T * l.toMatrixᴴ ∨
          W = l.toMatrix * ctx.T ∨ W = l.toMatrixᴴ * ctx.T)
    (r₀ s₀ i j : Bus B) (hPivot : H r₀ s₀ ≠ 0) (hij : i ≠ j)
    (hDef :
      (∃ k : Bus B,
        H r₀ s₀ * compressedEffect ctx.ω.matrix W k i j -
          H i j * compressedEffect ctx.ω.matrix W k r₀ s₀ ≠ 0) ∨
      H r₀ s₀ • fullMatterBlock ctx.ω.matrix W j i -
        H i j • fullMatterBlock ctx.ω.matrix W s₀ r₀ ≠ 0) :
    False := by
  have hlG : l.toMatrix ∈ ctx.G := hLeg.1 l hl
  have hWG : W ∈ ctx.G := by
    rcases hW with rfl | rfl | rfl | rfl
    · exact ctx.hG_mul _ ctx.hT_mem _ hlG
    · exact ctx.hG_mul _ ctx.hT_mem _ (ctx.hG_adj _ hlG)
    · exact ctx.hG_mul _ hlG _ ctx.hT_mem
    · exact ctx.hG_mul _ (ctx.hG_adj _ hlG) _ ctx.hT_mem
  have hrs : r₀ ≠ s₀ := fun h => hPivot (h ▸ hDiag r₀)
  rcases hDef with ⟨k, hk⟩ | hMat
  · apply hk
    exact (strict_defects_iff_ann (compressedEffect ctx.ω.matrix W k) H r₀ s₀ hrs hPivot).mpr
      (fun X hd ht => (ctx.hAnn W hWG X ((hKern X).mpr ⟨hd, ht⟩)).2 k) i j hij
  · apply hMat
    have hEq := fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hWG r₀ s₀ hPivot j i hij.symm
    rw [hEq, smul_smul, smul_smul]
    have hCoeff : H r₀ s₀ * H i j * (H r₀ s₀)⁻¹ = H i j := by
      rw [mul_comm (H r₀ s₀), mul_assoc, mul_inv_cancel₀ hPivot, mul_one]
    rw [hCoeff, sub_self]

/-- Pure bus-permutation gate `I_4 ⊗ₖ P_σ` sending `(p, x) ↦ (p, σ x)`. -/
def busPermGate (σ : Equiv.Perm (Bus B)) : Gate B :=
  Matrix.of fun (r c : Whole (Bus B)) => if r.1 = c.1 ∧ r.2 = σ c.2 then (1 : ℂ) else 0

private lemma compressedEffect_mul_busPerm (ω : PMat) (T : Gate B) (σ : Equiv.Perm (Bus B))
    (k i j : Bus B) :
    compressedEffect ω (T * busPermGate σ) k i j = compressedEffect ω T k (σ i) (σ j) := by
  have hBlk (x : Bus B) : columnBlock (T * busPermGate σ) k x = columnBlock T k (σ x) := by
    ext p q
    simp only [columnBlock, Matrix.of_apply, Matrix.mul_apply,
      Fintype.sum_prod_type (α₁ := Path) (α₂ := Bus B), busPermGate]
    rw [Finset.sum_eq_single q]
    · rw [Finset.sum_eq_single (σ x)]
      · simp
      · intro m _ hm; simp [hm]
      · simp
    · intro r _ hr
      refine Finset.sum_eq_zero fun m _ => ?_
      simp [hr]
    · simp
  rw [← wordObservable_population, ← wordObservable_population]
  change (ω * columnBlock ((T * busPermGate σ)ᴴ * busProj k * (T * busPermGate σ)) i j).trace =
    (ω * columnBlock (Tᴴ * busProj k * T) (σ i) (σ j)).trace
  congr 2
  ext p q
  simp only [columnBlock, Matrix.of_apply, mul_busProj_mul, Matrix.conjTranspose_apply]
  refine Finset.sum_congr rfl fun r _ => ?_
  have h1 := congrFun (congrFun (hBlk i) r) p
  have h2 := congrFun (congrFun (hBlk j) r) q
  simpa [columnBlock] using congrArg₂ (fun x y => star x * y) h1 h2

/-- **Unconditional All-Bus Pure Bus-Permutation `H`-Rigidity Law:**
If ANY pure bus permutation `busPermGate σ` lies in `ctx.G` (for instance, ANY relocating
bus-permutation letter in `w`!), then `σ` MUST preserve the strict-B2 phase matrix `H` up to
a nonzero scalar: `∃ α ≠ 0, ∀ i j, H (σ i) (σ j) = α * H i j`! -/
theorem r3_3B3_busPerm_preserves_H_prop [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (σ : Equiv.Perm (Bus B)) (hPerm : busPermGate σ ∈ ctx.G) :
    ∃ α : ℂ, α ≠ 0 ∧ ∀ i j : Bus B, H (σ i) (σ j) = α * H i j := by
  obtain ⟨k, r₀, s₀, hrs, hPopNe⟩ := r3_terminal_has_nondiagonal_population ctx H hDiag hNe hKern
  have hEkL : InStrictB2L H (compressedEffect ctx.ω.matrix ctx.T k) :=
    mem_L_complex_of_ann_kern H hDiag hNe _ (fun X hd ht =>
      (ctx.hAnn ctx.T ctx.hT_mem X ((hKern X).mpr ⟨hd, ht⟩)).2 k)
  obtain ⟨dT, cT, hEk_eq⟩ := hEkL
  have hcT_ne : cT ≠ 0 := by
    intro hc0
    apply hPopNe
    rw [hEk_eq, hc0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hrs]
  have hTPerm : ctx.T * busPermGate σ ∈ ctx.G := ctx.hG_mul _ ctx.hT_mem _ hPerm
  have hEkP : InStrictB2L H (compressedEffect ctx.ω.matrix (ctx.T * busPermGate σ) k) :=
    mem_L_complex_of_ann_kern H hDiag hNe _ (fun X hd ht =>
      (ctx.hAnn _ hTPerm X ((hKern X).mpr ⟨hd, ht⟩)).2 k)
  obtain ⟨dP, cP, hEkP_eq⟩ := hEkP
  have hRel (i j : Bus B) : H (σ i) (σ j) = (cP / cT) * H i j := by
    by_cases hij : i = j
    · subst hij; simp [hDiag]
    · have hσ : σ i ≠ σ j := fun h => hij (σ.injective h)
      have hLHS : compressedEffect ctx.ω.matrix (ctx.T * busPermGate σ) k i j = cT * H (σ i) (σ j) := by
        rw [compressedEffect_mul_busPerm, hEk_eq, Matrix.add_apply,
          Matrix.diagonal_apply_ne _ hσ, zero_add, Matrix.smul_apply, smul_eq_mul]
      have hRHS : compressedEffect ctx.ω.matrix (ctx.T * busPermGate σ) k i j = cP * H i j := by
        rw [hEkP_eq, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
          Matrix.smul_apply, smul_eq_mul]
      have hEq : cT * H (σ i) (σ j) = cP * H i j := hLHS.symm.trans hRHS
      rw [div_mul_eq_mul_div, eq_div_iff hcT_ne, mul_comm (H (σ i) (σ j)), hEq]
  have hAlphaNe : cP / cT ≠ 0 := by
    intro h0
    apply hNe
    ext a b
    have h := hRel (σ.symm a) (σ.symm b)
    simpa [h0] using h
  exact ⟨cP / cT, hAlphaNe, hRel⟩

/-- **Immediate Idle-Label Relocation Obstruction Corollary (Arbitrary `B`):**
If ANY pure bus permutation `busPermGate σ ∈ ctx.G` maps ANY `H`-edge `(i, j)` (`H i j ≠ 0`)
to a non-edge `(σ i, σ j)` (`H (σ i) (σ j) = 0`) — for example moving ANY vertex of `supp(H)`
to an idle label — then `False` immediately! -/
theorem r3_3B3_no_terminal_of_busPerm_moves_H_edge [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (σ : Equiv.Perm (Bus B)) (hPerm : busPermGate σ ∈ ctx.G)
    (i j : Bus B) (hEdge : H i j ≠ 0) (hNonEdge : H (σ i) (σ j) = 0) :
    False := by
  obtain ⟨α, hα, hRel⟩ := r3_3B3_busPerm_preserves_H_prop ctx H hDiag hNe hKern σ hPerm
  have h := hRel i j
  rw [hNonEdge] at h
  exact mul_ne_zero hα hEdge h.symm

/-! ## Section 5: Exact Full-Sum Partial-Transpose Formula & Native `A_T = 0` PPT Return -/

/-- **Unconditional All-Bus Full-Sum Output Decomposition:**
For any `W ∈ ctx.G`, nonzero pivot `H r₀ s₀ ≠ 0`, and any bus matrix `ρ`,
`partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ) = ∑ i, ρ i i • M_{ii} + (H * ρ).trace • A_W`
where `M_{ii} = fullMatterBlock ω W i i` and `A_W = (H r₀ s₀)⁻¹ • fullMatterBlock ω W s₀ r₀`. -/
theorem r3_3B3_fullSum_output_formula [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (ρ : CMatrix (Bus B) (Bus B)) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) =
      (∑ i : Bus B, ρ i i • fullMatterBlock ctx.ω.matrix W i i) +
      (H * ρ).trace • ((H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀) := by
  let A_W : PMat := (H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀
  have hDecomp : ρ = ∑ i : Bus B, ∑ j : Bus B, ρ i j • Matrix.single i j (1 : ℂ) := by
    ext a b
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Matrix.single_apply]
    rw [Finset.sum_eq_single a]
    · rw [Finset.sum_eq_single b]
      · simp
      · intro j _ hjb; simp [hjb]
      · simp
    · intro i _ hia
      refine Finset.sum_eq_zero fun j _ => ?_
      simp [hia]
    · simp
  have hLin : partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ) =
      ∑ i : Bus B, ∑ j : Bus B, ρ i j • fullMatterBlock ctx.ω.matrix W i j := by
    have hKron : ctx.ω.matrix ⊗ₖ ρ =
        ∑ i : Bus B, ∑ j : Bus B, ρ i j • (ctx.ω.matrix ⊗ₖ Matrix.single i j (1 : ℂ)) := by
      conv_lhs => rw [hDecomp]
      ext ⟨p, a⟩ ⟨q, b⟩
      simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hKron, Matrix.mul_sum, Matrix.sum_mul]
    have hPT_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Gate B),
        partialTraceRight (∑ x ∈ s, f x) = ∑ x ∈ s, partialTraceRight (f x) := by
      intro ι s f; ext p q; simp only [partialTraceRight, Matrix.sum_apply]; rw [Finset.sum_comm]
    have hPT_smul : ∀ (c : ℂ) (M : Gate B),
        partialTraceRight (c • M) = c • partialTraceRight M := by
      intro c M; ext p q; simp [partialTraceRight, Matrix.smul_apply, Finset.mul_sum]
    rw [hPT_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_sum, Matrix.sum_mul, hPT_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, hPT_smul, partialTraceRight_matrixUnit_eq_fullMatterBlock]
  rw [hLin]
  have hSplit (i : Bus B) :
      (∑ j : Bus B, ρ i j • fullMatterBlock ctx.ω.matrix W i j) =
        ρ i i • fullMatterBlock ctx.ω.matrix W i i +
        (∑ j : Bus B, H j i * ρ i j) • A_W := by
    have hDiag0 : H i i * ρ i i = 0 := by rw [hDiag i, zero_mul]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
    congr 1
    rw [← Finset.add_sum_erase _ (fun j => H j i * ρ i j) (Finset.mem_univ i), hDiag0, zero_add,
      Finset.sum_smul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [fullMatterBlock_eq_phase_smul ctx H hDiag hKern W hW r₀ s₀ hPivot i j hij, smul_smul,
      mul_comm]
  simp_rw [hSplit, Finset.sum_add_distrib, ← Finset.sum_smul]
  congr 2
  change ∑ i : Bus B, ∑ j : Bus B, H j i * ρ i j = ∑ j : Bus B, ∑ i : Bus B, H j i * ρ i j
  rw [Finset.sum_comm]

/-- **Unconditional All-Bus Full-Sum Partial-Transpose Formula:**
`PT(partialTraceRight (W * (ω ⊗ₖ ρ) * Wᴴ)) = ∑ i, ρ i i • PT(M_{ii}) + (H * ρ).trace • PT(A_W)`. -/
theorem r3_3B3_fullSum_partialTranspose_formula [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (W : Gate B) (hW : W ∈ ctx.G) (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (ρ : CMatrix (Bus B) (Bus B)) :
    Classification.partialTranspose (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ ρ) * Wᴴ)) =
      (∑ i : Bus B, ρ i i • Classification.partialTranspose (fullMatterBlock ctx.ω.matrix W i i)) +
      (H * ρ).trace •
        Classification.partialTranspose ((H r₀ s₀)⁻¹ • fullMatterBlock ctx.ω.matrix W s₀ r₀) := by
  rw [r3_3B3_fullSum_output_formula ctx H hDiag hKern W hW r₀ s₀ hPivot ρ]
  have hAdd : ∀ Y Z : PMat,
      Classification.partialTranspose (Y + Z) =
        Classification.partialTranspose Y + Classification.partialTranspose Z := fun _ _ => rfl
  have hSmul : ∀ (c : ℂ) (Y : PMat),
      Classification.partialTranspose (c • Y) = c • Classification.partialTranspose Y :=
    fun _ _ => rfl
  rw [hAdd, Classification.partialTranspose_sum, hSmul]
  simp_rw [hSmul]

/-- **Unconditional All-Bus Full-Sum `A_T = 0` PPT Theorem:**
If ONE nonzero `H`-edge `(r₀, s₀)` has zero full matter transfer (`fullMatterBlock ω T s₀ r₀ = 0`,
which kills `A_T`!) and every occupied basis output (`ρ i i ≠ 0`) has a PPT output
`PT(fullMatterBlock ω T i i) ⪰ 0`, then `PT(partialTraceRight (T * (ω ⊗ₖ ρ) * Tᴴ))` is PSD
for every PSD `ρ`! -/
theorem r3_3B3_fullSum_ppt_of_AT_zero_and_basis_ppt [Nonempty B] (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (hAT0 : fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hBasisPPT : ∀ i : Bus B, ρ i i ≠ 0 →
      (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ))).PosSemidef := by
  rw [r3_3B3_fullSum_partialTranspose_formula ctx H hDiag hKern ctx.T ctx.hT_mem r₀ s₀ hPivot ρ,
    hAT0, smul_zero]
  have hPT0 : Classification.partialTranspose (0 : PMat) = 0 := by ext p q; rfl
  rw [hPT0, smul_zero, add_zero]
  refine Matrix.posSemidef_sum _ fun i _ => ?_
  by_cases h0 : ρ i i = 0
  · rw [h0, zero_smul]; exact Matrix.PosSemidef.zero
  · have hDiagNonneg : 0 ≤ (ρ i i).re ∧ (ρ i i).im = 0 := by
      have hQuad := hρ.2 (Finsupp.single i (1 : ℂ))
      simp only [Finsupp.sum_single_index, star_zero, zero_mul, mul_zero, star_one, one_mul,
        mul_one] at hQuad
      exact ⟨(Complex.nonneg_iff.mp hQuad).1, (Complex.nonneg_iff.mp hQuad).2.symm⟩
    have hReal : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl (by simp [hDiagNonneg.2])
    rw [hReal]
    have hSmul : ((ρ i i).re : ℂ) •
          Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i) =
        (ρ i i).re • Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i) := rfl
    rw [hSmul]
    exact (hBasisPPT i h0).smul hDiagNonneg.1

/-- **Direct Native-Output `A_T = 0` PPT Return Theorem (Arbitrary Finite Nonempty `B`):** -/
theorem r3_3B3_not_gie_of_AT_zero_and_basis_ppt [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (r₀ s₀ : Bus B) (hPivot : H r₀ s₀ ≠ 0)
    (hAT0 : fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hBasisPPT : ∀ i : Bus B, ρ i i ≠ 0 →
      (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply not_gie_of_ppt_return m
  rw [← hNative]
  exact r3_3B3_fullSum_ppt_of_AT_zero_and_basis_ppt ctx H hDiag hKern r₀ s₀ hPivot hAT0 ρ hρ hBasisPPT

/-- **Unified Arbitrary-Bus `3B-III` Consumer Discharge (`ROUTE-B2-R3-3B3-SIGNED-PACKET-ORBIT-PPT`):**
Discharges `r3_3B3_not_gie_of_multisplit_trichotomy` (Module #97 L717) directly to
`¬ thresholdCompatible .pos (entanglementSignal m) (1/100) (1/1000)` from ANY of:
  (1) a strict-kernel defect of ANY observable `O ∈ InSignedPacketSpan ctx` (including `T * l^{±1}`,
      `l^{±1} * T`, split-projector localized `Z_s ⊗ (Q_u + Q_j)`, odd-cycle singletons, `D`-conjugates,
      or frozen prefix family `ℱ`),
  (2) ANY pure bus-permutation letter `busPermGate σ ∈ ctx.G` moving an `H`-edge to a non-edge,
  (3) `A_T = 0` on one nonzero `H`-edge with PPT occupied basis outputs (`fullSum_ppt`),
  (4) labelwise spectator-factor partition (`r3_3B3_labelwise_partition_ppt`), OR
  (5) scalar adjoint order reflection (`T Z_ord Tᴴ`). -/
theorem r3_3B3_not_gie_of_signed_packet_orbit_or_fullSum_ppt [Nonempty B]
    (m : Model) (ctx : QuantumContext B)
    (H : CMatrix (Bus B) (Bus B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ (H * X).trace = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b d : Qubit, ctx.ω.matrix (0, b) (0, d) = ctx.ω.matrix (1, b) (1, d))
    (hEqB : ∀ a d : Qubit, ctx.ω.matrix (a, 0) (d, 0) = ctx.ω.matrix (a, 1) (d, 1))
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hTerm : ctx.T = localCircuit w)
    (ρ : CMatrix (Bus B) (Bus B)) (hρ : ρ.PosSemidef)
    (hNative : partialTraceRight (ctx.T * (ctx.ω.matrix ⊗ₖ ρ) * ctx.Tᴴ) =
      (FrozenCarrier.nativeOutput m.core m.point).marginalRight.matrix)
    (hOrbitOrPPT :
      ¬ ((∀ l ∈ w, match l with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) ∨
          ∃ (pre : List (LocalLetter B)) (l : LocalLetter B) (post : List (LocalLetter B)),
            w = pre ++ l :: post ∧
            ∀ v ∈ pre ++ post, match v with | .siteA g | .siteB g => IsR3SplitOrLocal g ∅) →
      (∃ (O : Gate B) (_ : InSignedPacketSpan ctx O)
         (r₀ s₀ i j : Bus B) (_ : H r₀ s₀ ≠ 0) (_ : i ≠ j),
         H r₀ s₀ * compressedObservable ctx.ω.matrix O i j -
           H i j * compressedObservable ctx.ω.matrix O r₀ s₀ ≠ 0) ∨
      (∃ (σ : Equiv.Perm (Bus B)) (_ : busPermGate σ ∈ ctx.G) (i j : Bus B),
         H i j ≠ 0 ∧ H (σ i) (σ j) = 0) ∨
      (∃ (r₀ s₀ : Bus B), H r₀ s₀ ≠ 0 ∧
         fullMatterBlock ctx.ω.matrix ctx.T s₀ r₀ = 0 ∧
         ∀ i : Bus B, ρ i i ≠ 0 →
           (Classification.partialTranspose (fullMatterBlock ctx.ω.matrix ctx.T i i)).PosSemidef) ∨
      (∃ (comp : Bus B → Bus B),
         (∀ i j, comp i ≠ comp j → H i j = 0) ∧
         ∀ (r k : Bus B),
           (∃ (x : Qubit → ℂ) (F : Matrix Qubit (Whole (Bus B)) ℂ),
             ∀ a b p u, comp u = r → ctx.T ((a, b), k) (p, u) = x a * F b (p, u)) ∨
           (∃ (x : Qubit → ℂ) (F : Matrix Qubit (Whole (Bus B)) ℂ),
             ∀ a b p u, comp u = r → ctx.T ((a, b), k) (p, u) = F a (p, u) * x b)) ∨
      (∃ f : Bus B → Qubit,
         ctx.T * outputOrderSign Prod.fst * ctx.Tᴴ =
           Matrix.diagonal (fun i : Whole (Bus B) => if f i.2 = 0 then 1 else -1))) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  refine r3_3B3_not_gie_of_multisplit_trichotomy m ctx H hH hDiag hNe hKern c₀ hCard
    hEqA hEqB w hLeg hTerm ?_
  intro hNotAtMostOne
  rcases hOrbitOrPPT hNotAtMostOne with
    ⟨O, hO, r₀, s₀, i, j, hPivot, hij, hDef⟩ |
    ⟨σ, hPerm, i, j, hEdge, hNon⟩ |
    ⟨r₀, s₀, hPivot, hAT0, hBasis⟩ |
    ⟨comp, hHcomp, hLabel⟩ |
    ⟨f, hScalar⟩
  · exact (r3_3B3_no_terminal_of_signedPacketSpan_defect ctx H hDiag hKern O hO
      r₀ s₀ i j hPivot hij hDef).elim
  · exact (r3_3B3_no_terminal_of_busPerm_moves_H_edge ctx H hDiag hNe hKern
      σ hPerm i j hEdge hNon).elim
  · right; right
    rw [← hNative]
    exact r3_3B3_fullSum_ppt_of_AT_zero_and_basis_ppt ctx H hDiag hKern r₀ s₀ hPivot hAT0 ρ hρ hBasis
  · right; right
    rw [← hNative]
    exact r3_3B3_labelwise_partition_ppt ctx H hKern comp hHcomp ctx.T ctx.hT_mem hLabel ρ hρ
  · exact Or.inr (Or.inl ⟨f, hScalar⟩)

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3SplitProj3B3
