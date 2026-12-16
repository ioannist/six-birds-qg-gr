import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full

/-! # Rank-three split-or-local words

The strict shadow kernel supplies off-diagonal block vanishing through a Hermitian
coefficient. Same-site subgroup closure supplies the computational-basis
restriction at the inputs where admitted gates can split.
-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close

open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private lemma phase_ne_zero {z : ℂ} (hz : z * star z = 1) : z ≠ 0 := by
  intro h
  simp [h] at hz

private lemma column_has_entry (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (a : Qubit) :
    ∃ b, U b a ≠ 0 := by
  by_contra! h
  have he := congrFun (congrFun hU a) a
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at he

private lemma splitOrLocal_single_output {M : Type*} [Fintype M] [DecidableEq M]
    {g : CMatrix (Qubit × M) (Qubit × M)} {S : Set M} (hg : IsR3SplitOrLocal g S)
    {a b b' : Qubit} {u k k' : M} (h : g (b, k) (a, u) ≠ 0)
    (h' : g (b', k') (a, u) ≠ 0) : k = k' := by
  by_cases hu : u ∈ S
  · obtain ⟨j, c, m₀, m₁, φ₀, φ₁, ψ₀, ψ₁, _, _, _, hφ₀, hφ₁, _, _, _, h₀, h₁, _, _⟩ := hg.2 u hu
    fin_cases a
    · exact (by simpa [h₀, phase_ne_zero hφ₀] using h : b = c ∧ k = m₀).2.trans
        (by simpa [h₀, phase_ne_zero hφ₀] using h' : b' = c ∧ k' = m₀).2.symm
    · exact (by simpa [h₁, phase_ne_zero hφ₁] using h : b = c ∧ k = m₁).2.trans
        (by simpa [h₁, phase_ne_zero hφ₁] using h' : b' = c ∧ k' = m₁).2.symm
  · obtain ⟨m, U, _, _, hU⟩ := hg.1 u hu
    exact (by by_contra hn; exact h (by simp [hU, hn]) : k = m).trans
      (by by_contra hn; exact h' (by simp [hU, hn]) : k' = m).symm

private lemma mul_at_local_column {M : Type*} [Fintype M] [DecidableEq M]
    (g W : CMatrix (Qubit × M) (Qubit × M)) (u m : M) (U : CMatrix Qubit Qubit)
    (hW : ∀ b k a, W (b, k) (a, u) = if k = m then U b a else 0)
    (b a : Qubit) (k : M) :
    (g * W) (b, k) (a, u) = ∑ x : Qubit, g (b, k) (x, m) * U x a := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, hW, mul_ite]

/-- A same-site local transport ending at a splitting input has a monomial
qubit block, by applying the one-site classification to the product. -/
theorem r3_3B3_siteA_local_transport_ZNorm {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]
    (ctx : QuantumContext B)
    (hClass : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (g W : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hWG : localLiftA W ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u m : Qubit × B) (hm : m ∈ S)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hW : ∀ b k a, W (b, k) (a, u) = if k = m then U b a else 0) :
    IsZNorm2 U := by
  have hp : localLiftA (g * W) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hWG
  obtain ⟨S', hProduct⟩ := hClass _ hp
  obtain ⟨j, c, m₀, m₁, φ₀, φ₁, ψ₀, ψ₁, _, _, hne, hφ₀, hφ₁, _, _, _, h₀, h₁, _, _⟩ :=
    hSplit.2 m hm
  have hPair (a : Qubit) : U 0 a = 0 ∨ U 1 a = 0 := by
    by_contra! h
    have hleft : (g * W) (c, m₀) (a, u) ≠ 0 := by
      rw [mul_at_local_column g W u m U hW]
      simp [Fin.sum_univ_two, h₀, h₁, hne, mul_ne_zero (phase_ne_zero hφ₀) h.1]
    have hright : (g * W) (c, m₁) (a, u) ≠ 0 := by
      rw [mul_at_local_column g W u m U hW]
      simp [Fin.sum_univ_two, h₀, h₁, hne.symm, mul_ne_zero (phase_ne_zero hφ₁) h.2]
    exact hne (splitOrLocal_single_output hProduct hleft hright)
  rcases hPair 0 with h00 | h10 <;> rcases hPair 1 with h01 | h11
  · have he := congrFun (congrFun hU 0) 0
    have he' := congrFun (congrFun hU 1) 1
    have ho := congrFun (congrFun hU 0) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h00, h01] at he he' ho
    rcases ho with h | h
    · simp [h] at he
    · simp [h] at he'
  · exact Or.inl ⟨h00, h11⟩
  · exact Or.inr ⟨h01, h10⟩
  · have he := congrFun (congrFun hU 0) 0
    have he' := congrFun (congrFun hU 1) 1
    have ho := congrFun (congrFun hU 0) 1
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, h10, h11] at he he' ho
    rcases ho with h | h
    · simp [h] at he
    · simp [h] at he'

section SiteASubgroup

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Labels split by some admitted site-A element. -/
def r3SiteASplitSupport (ctx : QuantumContext B) : Set (Qubit × B) :=
  {u | ∃ g S, localLiftA g ∈ ctx.G ∧ IsR3SplitOrLocal g S ∧ u ∈ S}

private lemma siteA_preserves_split_complement (ctx : QuantumContext B)
    (hClass : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (W : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hWG : localLiftA W ∈ ctx.G) {u m : Qubit × B} {a b : Qubit}
    (hu : u ∉ r3SiteASplitSupport ctx) (hEntry : W (b, m) (a, u) ≠ 0) :
    m ∉ r3SiteASplitSupport ctx := by
  obtain ⟨S, hS⟩ := hClass W hWG
  have huS : u ∉ S := fun h => hu ⟨W, S, hWG, hS, h⟩
  obtain ⟨k, U, hUl, hUr, hW⟩ := hS.1 u huS
  have hmk : m = k := by
    by_contra h
    exact hEntry (by simp [hW, h])
  subst k
  rintro ⟨g, Sg, hg, hSplit, hm⟩
  have hp : localLiftA (g * W) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ hg _ hWG
  obtain ⟨Sp, hProduct⟩ := hClass _ hp
  have hup : u ∉ Sp := fun h => hu ⟨g * W, Sp, hp, hProduct, h⟩
  obtain ⟨k, _, _, _, hLoc⟩ := hProduct.1 u hup
  obtain ⟨j, c, m₀, m₁, φ₀, φ₁, ψ₀, ψ₁, _, _, hne, hφ₀, hφ₁, _, _, _, h₀, h₁, _, _⟩ :=
    hSplit.2 m hm
  obtain ⟨a₀, ha₀⟩ : ∃ a, U 0 a ≠ 0 := by
    simpa [Matrix.conjTranspose_apply] using column_has_entry Uᴴ (by simpa using hUr) 0
  obtain ⟨a₁, ha₁⟩ : ∃ a, U 1 a ≠ 0 := by
    simpa [Matrix.conjTranspose_apply] using column_has_entry Uᴴ (by simpa using hUr) 1
  have hleft : (g * W) (c, m₀) (a₀, u) ≠ 0 := by
    rw [mul_at_local_column g W u m U hW]
    simp [Fin.sum_univ_two, h₀, h₁, hne, mul_ne_zero (phase_ne_zero hφ₀) ha₀]
  have hright : (g * W) (c, m₁) (a₁, u) ≠ 0 := by
    rw [mul_at_local_column g W u m U hW]
    simp [Fin.sum_univ_two, h₀, h₁, hne.symm, mul_ne_zero (phase_ne_zero hφ₁) ha₁]
  exact hne ((by by_contra h; exact hleft (by simp [hLoc, h]) : m₀ = k).trans
    (by by_contra h; exact hright (by simp [hLoc, h]) : m₁ = k).symm)

/-- Every nonzero matrix entry of an admitted A gate preserves membership in
the union of the site-A splitting sets. -/
theorem r3_3B3_siteA_split_support_invariant (ctx : QuantumContext B)
    (hClass : ∀ g, localLiftA g ∈ ctx.G → ∃ S, IsR3SplitOrLocal g S)
    (W : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hWG : localLiftA W ∈ ctx.G) {u m : Qubit × B} {a b : Qubit}
    (hEntry : W (b, m) (a, u) ≠ 0) :
    u ∈ r3SiteASplitSupport ctx ↔ m ∈ r3SiteASplitSupport ctx := by
  have hAdj : localLiftA Wᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hWG
  have hEntryAdj : Wᴴ (a, u) (b, m) ≠ 0 := by
    simpa [Matrix.conjTranspose_apply] using star_ne_zero.mpr hEntry
  exact ⟨fun hu => not_imp_not.mp
      (fun hm => siteA_preserves_split_complement ctx hClass Wᴴ hAdj hm hEntryAdj) hu,
    fun hm => not_imp_not.mp
      (fun hu => siteA_preserves_split_complement ctx hClass W hWG hu hEntry) hm⟩

end SiteASubgroup

section OffDiagonal

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- Under the strict B2 kernel, a Hermitian left support that kills the right
support forces the entire off-diagonal response to vanish. This applies to any
admitted product, before any classification of the product's columns. -/
theorem r3_3B3_offdiag_zero_of_hermitian_support
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (u v : Qubit × B) (huv : u ≠ v) (P : CMatrix Path Path) (hP : P.IsHermitian) :
    let Φ := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ)
    P * Φ = Φ → Φ * P = 0 → Φ = 0 := by
  dsimp only
  intro hL hR
  obtain ⟨C, hCHerm, hOff, _⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern W hW
  by_cases hC : C = 0
  · rw [hOff u v huv, hC, smul_zero]
  · have hZero := r3_3B3_scalar_zero_of_herm_proj C _ (H v u) hCHerm hC
      (hOff u v huv) ⟨P, hP, hL, hR⟩
    rw [hOff u v huv, hZero, zero_smul]

end OffDiagonal

section InitialWords

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

theorem r3_3B3_word2_nil (ctx : QuantumContext B) :
    Is3B3Word2 ctx [] := by
  intro u
  refine Or.inl ⟨u, 1, by simp, by simp, ?_, ?_⟩
  · simpa using separableMatrix_partialTranspose_posSemidef ctx.ω.matrix ctx.hSep
  · intro p q k
    by_cases h : k = u <;> simp [localCircuit, Matrix.one_apply, h]

private lemma split_relative_phase {φ₀ φ₁ ψ₀ ψ₁ : ℂ}
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hψ₀ : ψ₀ * star ψ₀ = 1)
    (hOpp : star ψ₁ * φ₁ = -(star ψ₀ * φ₀)) :
    let d := ψ₀ * star φ₀
    d * star d = 1 ∧ ψ₀ = d * φ₀ ∧ ψ₁ = -(d * φ₁) := by
  dsimp only
  have hφ₀' : star φ₀ * φ₀ = 1 := by rwa [mul_comm]
  have hφ₁' : star φ₁ * φ₁ = 1 := by rwa [mul_comm]
  have hh := congrArg star hOpp
  simp only [star_mul', star_star, star_neg] at hh
  refine ⟨?_, ?_, ?_⟩
  · rw [star_mul', star_star]
    calc ψ₀ * star φ₀ * (star ψ₀ * φ₀) = (ψ₀ * star ψ₀) * (star φ₀ * φ₀) := by ring
      _ = 1 := by rw [hψ₀, hφ₀', mul_one]
  · rw [mul_assoc, hφ₀', mul_one]
  · calc ψ₁ = (ψ₁ * star φ₁) * φ₁ := by rw [mul_assoc, hφ₁', mul_one]
      _ = -(ψ₀ * star φ₀ * φ₁) := by rw [hh]; ring

/-- The first split constructs both columns of a Type 2A block. The lock
witnesses use its computational-basis output vectors. -/
theorem r3_3B3_word2_single_siteA (ctx : QuantumContext B)
    (hEqA : ∀ b₁ b₂ : Qubit, ctx.ω.matrix (0, b₁) (0, b₂) = ctx.ω.matrix (1, b₁) (1, b₂))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S) :
    Is3B3Word2 ctx [.siteA g] := by
  intro u
  have hEntry (a' b' a b : Qubit) (k v : Qubit × B) :
      localCircuit [.siteA g] ((a', b'), k) ((a, b), v) =
        g (a', k) (a, v) * (1 : CMatrix Qubit Qubit) b' b := by
    simp [localCircuit, LocalLetter.toMatrix, Matrix.one_apply, mul_comm]
  by_cases hu : u ∈ S
  · right; left
    obtain ⟨j, c, m₀, m₁, φ₀, φ₁, ψ₀, ψ₁, hju, _, hm, hφ₀, hφ₁, hψ₀, _, hOpp,
      h₀, h₁, hj₀, hj₁⟩ := hSplit.2 u hu
    let d := ψ₀ * star φ₀
    obtain ⟨hd, hψ₀', hψ₁'⟩ := split_relative_phase hφ₀ hφ₁ hψ₀ hOpp
    let U : CMatrix Qubit Qubit := fun x y =>
      if y = 0 then (if x = c then 1 else 0) else if x = 1 - c then d else 0
    let L₀ : Matrix Qubit Path ℂ := fun b q => if q = (0, b) then φ₀ else 0
    let L₁ : Matrix Qubit Path ℂ := fun b q => if q = (1, b) then φ₁ else 0
    have hd' : star d * d = 1 := by rw [mul_comm]; exact hd
    have hφ₀' : star φ₀ * φ₀ = 1 := by rwa [mul_comm]
    have hφ₁' : star φ₁ * φ₁ = 1 := by rwa [mul_comm]
    have hUl : Uᴴ * U = 1 := by
      ext a b
      fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> exact hd'
    have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hUl
    have hZ : IsZNorm2 U := by
      fin_cases c
      · exact Or.inr ⟨by simp [U], by simp [U]⟩
      · exact Or.inl ⟨by simp [U], by simp [U]⟩
    have hL₀r : L₀ * L₀ᴴ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [L₀, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> exact hφ₀
    have hL₁r : L₁ * L₁ᴴ = 1 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [L₁, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> exact hφ₁
    have hL₀₁ : L₀ * L₁ᴴ = 0 := by
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [L₀, L₁, Matrix.mul_apply, Matrix.conjTranspose_apply]
    have hLcomp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1 := by
      ext ⟨a, b⟩ ⟨a', b'⟩
      fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;>
        simp [L₀, L₁, Matrix.mul_apply, Matrix.conjTranspose_apply] <;> first | exact hφ₀' | exact hφ₁'
    have hCompress (x : Qubit) (z : ℂ) (hz : z * star z = 1) (a b : Qubit) :
        let L : Matrix Qubit Path ℂ := fun b q => if q = (x, b) then z else 0
        (L * ctx.ω.matrix * Lᴴ) a b = ctx.ω.matrix (x, a) (x, b) := by
      dsimp only
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_eq_single (x, b)]
      · rw [Finset.sum_eq_single (x, a)]
        · simp only [ite_true]
          linear_combination ctx.ω.matrix (x, a) (x, b) * hz
        · intro p _ hp
          simp [hp]
        · simp
      · intro p _ hp
        simp [hp]
      · simp
    have hLeq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ := by
      ext a b
      exact (hCompress 0 φ₀ hφ₀ a b).trans ((hEqA a b).trans (hCompress 1 φ₁ hφ₁ a b).symm)
    refine ⟨m₀, m₁, j, U, 1, L₀, L₁, hm, hju, hUl, hUr, by simp, by simp,
      hL₀r, hL₁r, hL₀₁, hLcomp, hLeq, ?_, ?_, Or.inl hZ, Or.inl hZ, Or.inl rfl⟩
    · intro a' b' a b k
      rw [hEntry]
      by_cases hk : k = m₀
      · subst k
        fin_cases a <;> by_cases hb : b' = b <;>
          simp [h₀, h₁, U, L₀, Matrix.one_apply, hm, hb, eq_comm]
      · by_cases hk' : k = m₁
        · subst k
          fin_cases a <;> by_cases hb : b' = b <;>
            simp [h₀, h₁, U, L₁, Matrix.one_apply, hm, hb, eq_comm]
        · fin_cases a <;> simp [h₀, h₁, hk, hk']
    · intro a' b' a b k
      rw [hEntry]
      change _ = if k = m₀ then U a' 1 * ((1 : CMatrix Qubit Qubit) * L₀) b' (a, b)
        else if k = m₁ then -(U a' 1 * ((1 : CMatrix Qubit Qubit) * L₁) b' (a, b)) else 0
      simp only [Matrix.one_mul]
      have he₀ : ψ₀ = d * φ₀ := hψ₀'
      have he₁ : ψ₁ = -(d * φ₁) := hψ₁'
      by_cases hk : k = m₀
      · subst k
        fin_cases a <;> by_cases hb : b' = b <;>
          simp [hj₀, hj₁, U, L₀, Matrix.one_apply, hm, hb, eq_comm, he₀]
      · by_cases hk' : k = m₁
        · subst k
          fin_cases a <;> by_cases hb : b' = b <;> by_cases ha : a' = 1 - c <;>
            simp [hj₀, hj₁, U, L₁, Matrix.one_apply, hm, hb, ha, eq_comm, he₁, mul_comm]
        · fin_cases a <;> simp [hj₀, hj₁, hk, hk']
  · left
    obtain ⟨m, U, hUl, hUr, hU⟩ := hSplit.1 u hu
    let I : CMatrix Qubit Qubit := 1
    refine ⟨m, U ⊗ₖ I, ?_, ?_, ?_, ?_⟩
    · simp [I, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUl]
    · simp [I, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hUr]
    · exact partialTranspose_conj_local_posSemidef U I ctx.ω.matrix
        (separableMatrix_partialTranspose_posSemidef ctx.ω.matrix ctx.hSep)
    · rintro ⟨a', b'⟩ ⟨a, b⟩ k
      rw [hEntry, hU]
      by_cases hk : k = m <;> simp [I, hk, Matrix.kroneckerMap_apply]

theorem r3_3B3_word2_single_siteB (ctx : QuantumContext B)
    (hEqB : ∀ a₁ a₂ : Qubit, ctx.ω.matrix (a₁, 0) (a₂, 0) = ctx.ω.matrix (a₁, 1) (a₂, 1))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S) :
    Is3B3Word2 ctx [.siteB g] := by
  have h := is3B3Word2_swap ctx.swap [.siteA g]
    (r3_3B3_word2_single_siteA ctx.swap hEqB g S hSplit)
  have hCtx : ctx.swap.swap = ctx := by cases ctx; rfl
  simpa [hCtx, LocalLetter.swap] using h

end InitialWords

section FixedSpectator

private lemma ppt_of_weighted_basis_outputs {M : Type*} [Fintype M]
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef)
    (f : M → CMatrix Path Path)
    (hf : ∀ u, (Classification.partialTranspose (f u)).PosSemidef) :
    (Classification.partialTranspose (∑ u, ρ u u • f u)).PosSemidef := by
  have hPT : Classification.partialTranspose (∑ u, ρ u u • f u) =
      ∑ u, ρ u u • Classification.partialTranspose (f u) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  apply Matrix.posSemidef_sum
  intro u _
  obtain ⟨hRe, hIm⟩ := RCLike.nonneg_iff.mp (hρ.diag_nonneg (i := u))
  have he : ρ u u = ((ρ u u).re : ℂ) := Complex.ext rfl hIm
  have hs : ((ρ u u).re : ℂ) • Classification.partialTranspose (f u) =
      (ρ u u).re • Classification.partialTranspose (f u) := by
    ext p q
    simp [Complex.real_smul]
  rw [he, hs]
  exact (hf u).smul hRe

private lemma single_input_block_sum {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (ω : CMatrix Path Path) (u v : M) :
    partialTraceRight (W * (ω ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) =
      ∑ k : M, (Matrix.of fun p q : Path => W (p, k) (q, u)) * ω *
        (Matrix.of fun p q : Path => W (p, k) (q, v))ᴴ := by
  ext p q
  simp only [partialTraceRight, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply, Matrix.of_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single v]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single u]
    · simp
    · intro z _ hz
      simp [Ne.symm hz]
    · simp
  · intro z _ hz
    rw [Finset.sum_eq_zero]
    · simp
    · intro x _
      simp [Ne.symm hz]
  · simp

private lemma siteB_mul_fixed_A {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (W : CMatrix (Whole M) (Whole M))
    (u : M) (x : Qubit → ℂ) (F : M → Matrix Qubit Path ℂ)
    (h : ∀ a' b' k p, W ((a', b'), k) (p, u) = x a' * F k b' p) :
    ∃ F' : M → Matrix Qubit Path ℂ,
      ∀ a' b' k p, (localLiftB g * W) ((a', b'), k) (p, u) = x a' * F' k b' p := by
  refine ⟨fun k b' p => ∑ t : Qubit, ∑ l : M, g (b', k) (t, l) * F l t p, ?_⟩
  intro a' b' k p
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, localLiftB_apply]
  rw [Finset.sum_eq_single a']
  · simp only [ite_true, one_mul, Finset.mul_sum, h]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun l _ => ?_
    ring
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

private lemma fixed_A_cross_term
    (ω : CMatrix Path Path) (x y : Qubit → ℂ) (L R : Matrix Qubit Path ℂ)
    (a b a' b' : Qubit) :
    ((Matrix.of fun p : Path => fun q : Path => x p.1 * L p.2 q) * ω *
       (Matrix.of fun p : Path => fun q : Path => y p.1 * R p.2 q)ᴴ) (a, b) (a', b') =
      (L * ω * Rᴴ) b b' * x a * star (y a') := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply, star_mul']
  simp only [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
/-- A site-B update preserves a fixed pure site-A output on a basis input.
The result applies to every site-B gate, including splits and re-merges. -/
theorem r3_3B3_siteB_basis_ppt_of_fixed_A
    (ω : CMatrix Path Path) (hω : ω.PosSemidef)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (u : Qubit × B)
    (x : Qubit → ℂ) (F : (Qubit × B) → Matrix Qubit Path ℂ)
    (hFixed : ∀ a' b' k p, W ((a', b'), k) (p, u) = x a' * F k b' p) :
    let V := localLiftB g * W
    (Classification.partialTranspose
      (partialTraceRight (V * (ω ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  dsimp only
  obtain ⟨F', hV⟩ := siteB_mul_fixed_A g W u x F hFixed
  have hBlock (k : Qubit × B) :
      (Matrix.of fun p q : Path => (localLiftB g * W) (p, k) (q, u)) =
        (fun (a', b') q => x a' * F' k b' q) := by
    ext ⟨a', b'⟩ q
    exact hV a' b' k q
  rw [single_input_block_sum]
  simp only [hBlock]
  have hPT_sum (f : (Qubit × B) → CMatrix Path Path) :
      Classification.partialTranspose (∑ k, f k) =
        ∑ k, Classification.partialTranspose (f k) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT_sum]
  exact Finset.sum_induction _ (fun X : CMatrix Path Path => X.PosSemidef)
    (fun _ _ h₁ h₂ => h₁.add h₂) Matrix.PosSemidef.zero
    (fun k _ => r3_3B3_rank1A_gen_ppt ω hω x (F' k))

/-- Orthogonal fixed site-A outputs kill the cross response after any admitted
site-B update, even when site B merges mediator labels. -/
theorem r3_3B3_siteB_offdiag_zero_of_orthogonal_A
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (hW : W ∈ ctx.G)
    (u v : Qubit × B) (huv : u ≠ v)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (d : Qubit)
    (L R : (Qubit × B) → Matrix Qubit Path ℂ)
    (hL : ∀ a' b' k p, W ((a', b'), k) (p, u) = U a' d * L k b' p)
    (hR : ∀ a' b' k p, W ((a', b'), k) (p, v) = U a' (1 - d) * R k b' p) :
    let V := localLiftB g * W
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  let V := localLiftB g * W
  let Φ := partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ)
  change Φ = 0
  obtain ⟨L', hVL⟩ := siteB_mul_fixed_A g W u (fun a => U a d) L hL
  obtain ⟨R', hVR⟩ := siteB_mul_fixed_A g W v (fun a => U a (1 - d)) R hR
  have hFactor : ∃ M : CMatrix Qubit Qubit, ∀ a b a' b',
      Φ (a, b) (a', b') = M b b' * U a d * star (U a' (1 - d)) := by
    refine ⟨∑ k, L' k * ctx.ω.matrix * (R' k)ᴴ, fun a b a' b' => ?_⟩
    have hBlock (k : Qubit × B) :
        (Matrix.of fun p q : Path => V (p, k) (q, u)) =
          Matrix.of (fun p q : Path => U p.1 d * L' k p.2 q) := by
      ext ⟨c, e⟩ q
      exact hVL c e k q
    have hBlock' (k : Qubit × B) :
        (Matrix.of fun p q : Path => V (p, k) (q, v)) =
          Matrix.of (fun p q : Path => U p.1 (1 - d) * R' k p.2 q) := by
      ext ⟨c, e⟩ q
      exact hVR c e k q
    unfold Φ
    rw [single_input_block_sum]
    simp only [hBlock, hBlock', Matrix.sum_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact fixed_A_cross_term ctx.ω.matrix (fun a => U a d)
      (fun a => U a (1 - d)) (L' k) (R' k) a b a' b'
  obtain ⟨D, hD⟩ := hFactor
  obtain ⟨P, hP, hPL, hPR⟩ := r3_3B2_proj_rank1_A U hU d Φ
    ⟨D, fun a b a' b' => by rw [hD]; ring⟩
  exact r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern V
    (ctx.hG_mul _ hg _ hW) u v huv P hP hPL hPR

end FixedSpectator

section TypeFourTable

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The Type 4A matrix table with an arbitrary orthogonal unit-modulus
phase array. This records the column geometry used by the readout proof. -/
def Is3B3T4AGen (ctx : QuantumContext B) (w : List (LocalLetter B)) (u : Qubit × B) : Prop :=
  ∃ (m Q : Path → Qubit × B) (UA : CMatrix Qubit Qubit) (VB : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ),
    Function.Injective m ∧ Function.Injective Q ∧ Q (0, 0) = u ∧
    UAᴴ * UA = 1 ∧ UA * UAᴴ = 1 ∧
    (∀ a, (VB a)ᴴ * VB a = 1 ∧ VB a * (VB a)ᴴ = 1) ∧
    Ψᴴ * Ψ = 1 ∧ Ψ * Ψᴴ = 1 ∧
    (∀ q p, φ q p * star (φ q p) = 1) ∧
    (∀ q q', ∑ p, φ q p * star (φ q' p) = if q = q' then 4 else 0) ∧
    (∀ p, ∑ i : Path, ∑ j : Path, Ψ p i * ctx.ω.matrix i j * star (Ψ p j) = 1 / 4) ∧
    (∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = UA a q.1 * VB q.1 b q.2 * φ q p * Ψ p r) ∧
    ∀ (q : Path) (k : Qubit × B), (∀ p, k ≠ m p) → ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), k) (r, Q q) = 0

private lemma sum_path_entries (f : Path → ℂ) :
    (∑ p : Path, f p) = f (0, 0) + f (0, 1) + (f (1, 0) + f (1, 1)) := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma t4Phase_rows_orthogonal (γ : ℂ) (hγ : γ * star γ = 1) (q q' : Path) :
    ∑ p : Path, t4Phase γ q p * star (t4Phase γ q' p) = if q = q' then 4 else 0 := by
  rcases q with ⟨a, b⟩
  rcases q' with ⟨c, d⟩
  rw [sum_path_entries]
  have hγ' : γ * (starRingEnd ℂ) γ = 1 := hγ
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    norm_num [t4Phase, neg_mul, mul_neg, hγ'] <;> ring

/-- The frozen Type 4A invariant supplies the generalized phase table. -/
theorem r3_3B3_T4AGen_of_T4A (ctx : QuantumContext B) (w : List (LocalLetter B))
    (u : Qubit × B) (h : Is3B3T4A ctx w u) : Is3B3T4AGen ctx w u := by
  obtain ⟨m, Q, UA, VB, Ψ, γ, hm, hQ, hQu, hUAl, hUAr, hVB, hΨl, hΨr, hγ,
    hWeight, hIn, hOut, _, _, _, _⟩ := h
  exact ⟨m, Q, UA, VB, Ψ, t4Phase γ, hm, hQ, hQu, hUAl, hUAr, hVB, hΨl, hΨr,
    t4Phase_mul_star γ hγ, t4Phase_rows_orthogonal γ hγ, hWeight,
    fun q p a b ⟨x,y⟩ => hIn q p a b x y, fun q k hk a b ⟨x,y⟩ => hOut q k hk a b x y⟩

end TypeFourTable

section T4LocalB

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

omit [Nonempty B] in
private lemma t4_fixed_A_column
    (w : List (LocalLetter B)) (m Q : Path → Qubit × B) (hm : Function.Injective m)
    (UA : CMatrix Qubit Qubit) (VB : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hW_in : ∀ q p : Path, ∀ a' b' a b : Qubit,
      localCircuit w ((a', b'), m p) ((a, b), Q q) =
        UA a' q.1 * VB q.1 b' q.2 * φ q p * Ψ p (a, b))
    (hW_out : ∀ (q : Path) (k : Qubit × B), (∀ p : Path, k ≠ m p) → ∀ a' b' a b : Qubit,
      localCircuit w ((a', b'), k) ((a, b), Q q) = 0)
    (q : Path) :
    ∃ F : (Qubit × B) → Matrix Qubit Path ℂ,
      ∀ a' b' k r, localCircuit w ((a', b'), k) (r, Q q) = UA a' q.1 * F k b' r := by
  classical
  let F : (Qubit × B) → Matrix Qubit Path ℂ := fun k b' r =>
    if h : ∃ p : Path, k = m p then VB q.1 b' q.2 * φ q h.choose * Ψ h.choose r else 0
  refine ⟨F, fun a' b' k ⟨a, b⟩ => ?_⟩
  by_cases h : ∃ p : Path, k = m p
  · obtain ⟨p, rfl⟩ := h
    have hex : ∃ s : Path, m p = m s := ⟨p, rfl⟩
    have hp : hex.choose = p := hm hex.choose_spec.symm
    simp only [F, dif_pos hex, hp, hW_in]
    ring
  · have hk : ∀ p : Path, k ≠ m p := fun p hp => h ⟨p, hp⟩
    rw [hW_out q k hk]
    change 0 = _ * F k b' (a, b)
    rw [show F k b' (a, b) = 0 by exact dif_neg h, mul_zero]

/-- Type 4A retains a pure A factor on a diagonal mediator input after an
arbitrary site-B letter. -/
theorem r3_3B3_T4AGen_siteB_basis_ppt (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u : Qubit × B) (hT4 : Is3B3T4AGen ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftB g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, _, hQ0, _, _, _, _, _, _, _, _, hIn, hOut⟩ := hT4
  obtain ⟨F, hF⟩ := t4_fixed_A_column w m Q hm UA VB Ψ φ (fun q p a b x y => hIn q p a b (x,y))
    (fun q k hk a b x y => hOut q k hk a b (x,y)) (0, 0)
  exact r3_3B3_siteB_basis_ppt_of_fixed_A ctx.ω.matrix ctx.ω.positive g (localCircuit w) u
    (fun a => UA a 0) F (by simpa only [hQ0] using hF)

/-- Type 4A retains a pure A factor on a diagonal mediator input after an
arbitrary site-B letter. -/
theorem r3_3B3_T4A_siteB_basis_ppt (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u : Qubit × B) (hT4 : Is3B3T4A ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftB g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef :=
  r3_3B3_T4AGen_siteB_basis_ppt ctx w u (r3_3B3_T4AGen_of_T4A ctx w u hT4) g

end T4LocalB

section T4Conjugation

local notation "E" => fun i j : Qubit => Matrix.single i j (1 : ℂ)

/-- Conjugation by a qubit matrix as a complex linear map. -/
def r3QubitConj (U : CMatrix Qubit Qubit) :
    CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Qubit Qubit where
  toFun X := U * X * Uᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' r X := by simp

private lemma qubitConj_product (U V X : CMatrix Qubit Qubit) :
    r3QubitConj (U * V) X = r3QubitConj U (r3QubitConj V X) := by
  simp [r3QubitConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma qubitConj_adjoint (U X : CMatrix Qubit Qubit) :
    (r3QubitConj U X)ᴴ = r3QubitConj U Xᴴ := by
  simp [r3QubitConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private lemma matrix_units_expansion (X : CMatrix Qubit Qubit) :
    X = X 0 0 • E 0 0 + X 0 1 • E 0 1 + X 1 0 • E 1 0 + X 1 1 • E 1 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

private lemma conj_linear_combination_eq_zero
    (F : CMatrix Qubit Qubit →ₗ[ℂ] CMatrix Qubit Qubit)
    (hFstar : ∀ X, F Xᴴ = (F X)ᴴ) (hFone : F 1 = 0)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (h00 : U 0 0 ≠ 0) (h01 : U 0 1 ≠ 0)
    (hE : F (E 0 1) = 0) (hUE : F (r3QubitConj U (E 0 1)) = 0) :
    ∀ X, F X = 0 := by
  have hT : (E 0 1)ᴴ = E 1 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  have hE' : F (E 1 0) = 0 := by rw [← hT, hFstar, hE, Matrix.conjTranspose_zero]
  have hD : E 0 0 + E 1 1 = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  have hF11 : F (E 1 1) = -F (E 0 0) := by
    have h := congrArg F hD
    simp only [map_add, hFone] at h
    exact eq_neg_of_add_eq_zero_right h
  have hApply (X : CMatrix Qubit Qubit) : F X = (X 0 0 - X 1 1) • F (E 0 0) := by
    conv_lhs => rw [matrix_units_expansion X]
    simp only [map_add, map_smul, hE, hE', hF11, smul_zero, add_zero, smul_neg, sub_eq_add_neg, add_smul, neg_smul]
  let X := r3QubitConj U (E 0 1)
  have he (i j : Qubit) : X i j = U i 0 * star (U j 1) := by
    simp [X, r3QubitConj, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      Matrix.single_apply]
  have htr : X 0 0 + X 1 1 = 0 := by
    have h := congrFun (congrFun hU 1) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h
    rw [he, he]
    linear_combination (by simpa using h :
      star (U 0 1) * U 0 0 + star (U 1 1) * U 1 0 = 0)
  have hcoeff : X 0 0 - X 1 1 ≠ 0 := by
    intro h
    have hz : X 0 0 = 0 := by linear_combination (1 / 2 : ℂ) * (h + htr)
    rw [he] at hz
    exact mul_ne_zero h00 (star_ne_zero.mpr h01) hz
  have hF00 : F (E 0 0) = 0 := by
    have h : F X = 0 := hUE
    rw [hApply, smul_eq_zero] at h
    exact h.resolve_left hcoeff
  intro Y
  rw [hApply, hF00, smul_zero]

private lemma conj_eq_all_of_e00_and_entry
    (U V X : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hE : r3QubitConj U (E 0 0) = r3QubitConj V (E 0 0))
    (hNe : X 0 1 ≠ 0) (hEq : r3QubitConj U X = r3QubitConj V X) :
    ∀ Y, r3QubitConj U Y = r3QubitConj V Y := by
  let D := Uᴴ * V
  have hUr : U * Uᴴ = 1 := mul_eq_one_comm.mp hU
  have hDl : Dᴴ * D = 1 := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, hV]
  have hFixed (Z : CMatrix Qubit Qubit) (h : r3QubitConj U Z = r3QubitConj V Z) :
      r3QubitConj D Z = Z := by
    change r3QubitConj (Uᴴ * V) Z = Z
    rw [qubitConj_product, ← h, ← qubitConj_product, hU]
    simp [r3QubitConj]
  have hDX := hFixed X hEq
  have hDE := hFixed (E 0 0) hE
  have commute (Z : CMatrix Qubit Qubit) (h : r3QubitConj D Z = Z) : D * Z = Z * D := by
    change D * Z * Dᴴ = Z at h
    have hh := congrArg (· * D) h
    simpa only [Matrix.mul_assoc, hDl, Matrix.mul_one] using hh
  have hOff := commute _ hDE
  have h01 : D 0 1 = 0 := by
    have he := congrFun (congrFun hOff 0) 1
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using he.symm
  have h10 : D 1 0 = 0 := by
    have he := congrFun (congrFun hOff 1) 0
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.single_apply] using he
  have hDiag : D 0 0 = D 1 1 := by
    have he := congrFun (congrFun (commute X hDX) 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, h01, zero_mul, mul_zero, add_zero, zero_add] at he
    exact mul_right_cancel₀ hNe (he.trans (mul_comm _ _))
  have hDsc : D = D 0 0 • (1 : CMatrix Qubit Qubit) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [h01, h10, ← hDiag]
  have hDY (Y : CMatrix Qubit Qubit) : r3QubitConj D Y = Y := by
    change D * Y * Dᴴ = Y
    have hComm : D * Y = Y * D := by rw [hDsc, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    rw [hComm, Matrix.mul_assoc, mul_eq_one_comm.mp hDl, Matrix.mul_one]
  intro Y
  have hUV : U * D = V := by simp [D, ← Matrix.mul_assoc, hUr]
  rw [← hUV, qubitConj_product, hDY]

private lemma qubitConj_mul (D Z T : CMatrix Qubit Qubit) (hDl : Dᴴ * D = 1) :
    r3QubitConj D (Z * T) = r3QubitConj D Z * r3QubitConj D T := by
  simp only [r3QubitConj, LinearMap.coe_mk, AddHom.coe_mk, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Dᴴ D, hDl, Matrix.one_mul]

private lemma conj_eq_all_of_rank_one
    (U V X : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hX : X * Xᴴ = E 0 0) (hNe : X 0 1 ≠ 0)
    (hEq : r3QubitConj U X = r3QubitConj V X) :
    ∀ Y, r3QubitConj U Y = r3QubitConj V Y := by
  apply conj_eq_all_of_e00_and_entry U V X hU hV _ hNe hEq
  rw [← hX, qubitConj_mul U _ _ hU, qubitConj_mul V _ _ hV,
    ← qubitConj_adjoint U X, ← qubitConj_adjoint V X, hEq]

/-- The local-B equations for a Type 4 rectangle with phase parameter one
force the four local conjugations to agree when the relative frame has four
nonzero entries. The hypotheses are the two within-frame equations and the
two cross-frame equations for the first row. -/
private theorem r3_3B3_T4_localB_rigidity_gamma_one
    (W₀ W₁ W₂ W₃ U : CMatrix Qubit Qubit)
    (hW₀ : W₀ᴴ * W₀ = 1) (hW₁ : W₁ᴴ * W₁ = 1)
    (hW₂ : W₂ᴴ * W₂ = 1) (hW₃ : W₃ᴴ * W₃ = 1)
    (hU : Uᴴ * U = 1) (hUnz : ∀ i j, U i j ≠ 0) :
    let A := r3QubitConj W₀
    let B := r3QubitConj W₁
    let C := r3QubitConj W₂
    let D := r3QubitConj W₃
    let F := A - B + C - D
    F (E 0 1) = 0 → F (r3QubitConj U (E 0 1)) = 0 →
    (A + B - C - D) (E 0 0 * Uᴴ) = 0 →
    (A - B - C + D) (E 0 1 * Uᴴ) = 0 →
    A = B ∧ A = C ∧ A = D := by
  intro A B C D F hF0 hF1 hT hR
  have hFstar (X : CMatrix Qubit Qubit) : F Xᴴ = (F X)ᴴ := by
    simp only [F, A, B, C, D, LinearMap.add_apply, LinearMap.sub_apply,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, qubitConj_adjoint]
  have hFone : F 1 = 0 := by
    simp [F, A, B, C, D, r3QubitConj, mul_eq_one_comm.mp hW₀, mul_eq_one_comm.mp hW₁,
      mul_eq_one_comm.mp hW₂, mul_eq_one_comm.mp hW₃]
  have hF := conj_linear_combination_eq_zero F hFstar hFone U hU
    (hUnz 0 0) (hUnz 0 1) hF0 hF1
  have hHalf (Y : CMatrix Qubit Qubit) (h : Y + Y = 0) : Y = 0 := by
    have hh := congrArg (fun Z : CMatrix Qubit Qubit => (1 / 2 : ℂ) • Z) h
    dsimp only at hh
    rw [smul_add, ← add_smul, smul_zero] at hh
    norm_num at hh
    exact hh
  let X₀ := E 0 0 * Uᴴ
  let X₁ := E 0 1 * Uᴴ
  have hAD : A X₀ = D X₀ := by
    apply sub_eq_zero.mp
    apply hHalf
    calc (A X₀ - D X₀) + (A X₀ - D X₀) = F X₀ + (A + B - C - D) X₀ := by
            simp only [F, LinearMap.add_apply, LinearMap.sub_apply]
            abel
      _ = 0 := by rw [hF, hT, zero_add]
  have hAB : A X₁ = B X₁ := by
    apply sub_eq_zero.mp
    apply hHalf
    calc (A X₁ - B X₁) + (A X₁ - B X₁) = F X₁ + (A - B - C + D) X₁ := by
            simp only [F, LinearMap.add_apply, LinearMap.sub_apply]
            abel
      _ = 0 := by rw [hF, hR, zero_add]
  have hUnit (j : Qubit) : (E 0 j * Uᴴ) * (E 0 j * Uᴴ)ᴴ = E 0 0 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul]
    ext a b
    fin_cases j <;> fin_cases a <;> fin_cases b <;>
      simp [Matrix.mul_apply, Matrix.single_apply]
  have hNonzero (j : Qubit) : (E 0 j * Uᴴ) 0 1 ≠ 0 := by
    fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, hUnz]
  have hADall : A = D := by
    ext Y : 1
    exact conj_eq_all_of_rank_one W₀ W₃ X₀ hW₀ hW₃ (hUnit 0) (hNonzero 0) hAD Y
  have hABall : A = B := by
    ext Y : 1
    exact conj_eq_all_of_rank_one W₀ W₁ X₁ hW₀ hW₁ (hUnit 1) (hNonzero 1) hAB Y
  refine ⟨hABall, ?_, hADall⟩
  ext Y : 1
  have h := hF Y
  change ((A - B + C - D) Y) = 0 at h
  rw [← hABall, ← hADall] at h
  simp only [LinearMap.sub_apply, sub_self, zero_add] at h
  exact (sub_eq_zero.mp h).symm

private lemma hermitian_phase_separate (γ : ℂ) (hγ : γ ≠ star γ)
    (X Y : CMatrix Qubit Qubit) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hSum : X + γ • Y = 0) :
    X = 0 ∧ Y = 0 := by
  have hAdj := congrArg Matrix.conjTranspose hSum
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hX.eq, hY.eq,
    Matrix.conjTranspose_zero] at hAdj
  have hZero : (γ - star γ) • Y = 0 := by
    calc (γ - star γ) • Y = (X + γ • Y) - (X + star γ • Y) := by rw [sub_smul]; abel
      _ = 0 := by rw [hSum, hAdj, sub_self]
  have hY0 := (smul_eq_zero.mp hZero).resolve_left (sub_ne_zero.mpr hγ)
  exact ⟨by simpa [hY0] using hSum, hY0⟩

/-- For a nonreal phase the local-B equations can be tested on two Hermitian
qubit matrices. Their sum is the diagonal Pauli matrix, and the first matrix
has a nonzero off-diagonal entry. Agreement on both pins a local frame. -/
private theorem r3_3B3_T4_localB_rigidity_nonreal_tests
    (W₀ W₁ W₂ W₃ : CMatrix Qubit Qubit)
    (hW₀ : W₀ᴴ * W₀ = 1) (hW₁ : W₁ᴴ * W₁ = 1)
    (hW₂ : W₂ᴴ * W₂ = 1) (hW₃ : W₃ᴴ * W₃ = 1)
    (γ : ℂ) (hγ : γ ≠ star γ)
    (X Y : CMatrix Qubit Qubit) (hX : X.IsHermitian) (hY : Y.IsHermitian)
    (hZ : X + Y = E 0 0 - E 1 1) (hNe : X 0 1 ≠ 0) :
    let A := r3QubitConj W₀
    let B := r3QubitConj W₁
    let C := r3QubitConj W₂
    let D := r3QubitConj W₃
    let F := A - B + C - D
    F X = 0 → F Y = 0 →
    ((A - C) + γ • (B - D)) X = 0 →
    ((A - C) - γ • (B - D)) Y = 0 →
    A = B ∧ A = C ∧ A = D := by
  intro A B C D F hFX hFY ht hr
  have hHer (P Q Z : CMatrix Qubit Qubit) (h : Z.IsHermitian) :
      (r3QubitConj P Z - r3QubitConj Q Z).IsHermitian := by
    change (r3QubitConj P Z - r3QubitConj Q Z)ᴴ = _
    rw [Matrix.conjTranspose_sub, qubitConj_adjoint, qubitConj_adjoint, h.eq]
  have ht' : (A X - C X) + γ • (B X - D X) = 0 := ht
  have hr' : (A Y - C Y) + (-γ) • (B Y - D Y) = 0 := by
    simpa only [LinearMap.sub_apply, LinearMap.smul_apply, sub_eq_add_neg, neg_smul] using hr
  have hγ' : -γ ≠ star (-γ) := by
    intro hn
    rw [star_neg] at hn
    exact hγ (neg_inj.mp hn)
  obtain ⟨hACX, hBDX⟩ := hermitian_phase_separate γ hγ _ _
    (hHer W₀ W₂ X hX) (hHer W₁ W₃ X hX) ht'
  obtain ⟨hACY, hBDY⟩ := hermitian_phase_separate (-γ) hγ' _ _
    (hHer W₀ W₂ Y hY) (hHer W₁ W₃ Y hY) hr'
  have hJoin (Z : CMatrix Qubit Qubit) (hf : F Z = 0)
      (hac : A Z - C Z = 0) (hbd : B Z - D Z = 0) :
      A Z = B Z := by
    have h2 : (A Z - B Z) + (A Z - B Z) = 0 := by
      simpa [F, ← sub_eq_zero.mp hac, ← sub_eq_zero.mp hbd, sub_eq_add_neg,
        add_assoc, add_left_comm, add_comm] using hf
    have he := congrArg (fun Z : CMatrix Qubit Qubit => (1 / 2 : ℂ) • Z) h2
    dsimp only at he
    rw [smul_add, ← add_smul, smul_zero] at he
    norm_num at he
    exact sub_eq_zero.mp he
  have hCompare (P Q : CMatrix Qubit Qubit) (hP : Pᴴ * P = 1) (hQ : Qᴴ * Q = 1)
      (hCompX : r3QubitConj P X = r3QubitConj Q X)
      (hCompY : r3QubitConj P Y = r3QubitConj Q Y) :
      r3QubitConj P = r3QubitConj Q := by
    have hTwo : (2 : ℂ) • E 0 0 = X + Y + 1 := by
      rw [hZ]
      ext i j
      fin_cases i <;> fin_cases j <;> norm_num
    have hCompE : r3QubitConj P (E 0 0) = r3QubitConj Q (E 0 0) := by
      have hPone : r3QubitConj P 1 = 1 := by
        simp [r3QubitConj, mul_eq_one_comm.mp hP]
      have hQone : r3QubitConj Q 1 = 1 := by
        simp [r3QubitConj, mul_eq_one_comm.mp hQ]
      have h : (2 : ℂ) • r3QubitConj P (E 0 0) = (2 : ℂ) • r3QubitConj Q (E 0 0) := calc
        _ = r3QubitConj P ((2 : ℂ) • E 0 0) := (map_smul _ _ _).symm
        _ = r3QubitConj Q ((2 : ℂ) • E 0 0) := by
          rw [hTwo]
          simp only [map_add, hCompX, hCompY, hPone, hQone]
        _ = _ := map_smul _ _ _
      exact smul_right_injective _ (by norm_num : (2 : ℂ) ≠ 0) h
    ext Z : 1
    exact conj_eq_all_of_e00_and_entry P Q X hP hQ hCompE hNe hCompX Z
  have hAB : A = B := hCompare W₀ W₁ hW₀ hW₁ (hJoin X hFX hACX hBDX) (hJoin Y hFY hACY hBDY)
  have hAC : A = C := hCompare W₀ W₂ hW₀ hW₂ (sub_eq_zero.mp hACX) (sub_eq_zero.mp hACY)
  have hBD : B = D := hCompare W₁ W₃ hW₁ hW₃ (sub_eq_zero.mp hBDX) (sub_eq_zero.mp hBDY)
  exact ⟨hAB, hAC, hAB.trans hBD⟩

/-- The nonreal-phase local-B equations force the same conjugation at all four
labels when the relative frame has four nonzero entries. -/
private theorem r3_3B3_T4_localB_rigidity_nonreal
    (W₀ W₁ W₂ W₃ U : CMatrix Qubit Qubit)
    (hW₀ : W₀ᴴ * W₀ = 1) (hW₁ : W₁ᴴ * W₁ = 1)
    (hW₂ : W₂ᴴ * W₂ = 1) (hW₃ : W₃ᴴ * W₃ = 1)
    (hU : Uᴴ * U = 1) (hUnz : ∀ i j, U i j ≠ 0)
    (γ : ℂ) (hγ : γ ≠ star γ) :
    let A := r3QubitConj W₀
    let B := r3QubitConj W₁
    let C := r3QubitConj W₂
    let D := r3QubitConj W₃
    let F := A - B + C - D
    let T := (A - C) + γ • (B - D)
    let R := (A - C) - γ • (B - D)
    F (E 0 1) = 0 → F (r3QubitConj U (E 0 1)) = 0 →
    T (E 0 0 * Uᴴ) = 0 → T (E 1 1 * Uᴴ) = 0 →
    R (E 0 1 * Uᴴ) = 0 → R (E 1 0 * Uᴴ) = 0 →
    A = B ∧ A = C ∧ A = D := by
  intro A B C D F T R hF0 hF1 ht₀ ht₁ hr₀ hr₁
  let X := (U 0 0 • E 0 0 - U 1 1 • E 1 1) * Uᴴ
  let Y := (U 0 1 • E 0 1 - U 1 0 • E 1 0) * Uᴴ
  have hUr := mul_eq_one_comm.mp hU
  have hOff : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
    have he := congrFun (congrFun hUr 0) 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] using he
  have hOff' : U 0 0 * star (U 1 0) = -(U 0 1 * star (U 1 1)) :=
    eq_neg_of_add_eq_zero_left hOff
  have hZ : X + Y = E 0 0 - E 1 1 := by
    have hExpand : U 0 0 • E 0 0 - U 1 1 • E 1 1 +
        (U 0 1 • E 0 1 - U 1 0 • E 1 0) = (E 0 0 - E 1 1) * U := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
    change _ * Uᴴ + _ * Uᴴ = _
    rw [← Matrix.add_mul, hExpand, Matrix.mul_assoc, hUr, Matrix.mul_one]
  have hX00 (j : Qubit) : X 0 j = U 0 0 * star (U j 0) := by
    simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hX11 (j : Qubit) : X 1 j = -(U 1 1 * star (U j 1)) := by
    simp [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hXh : X.IsHermitian := by
    ext i j
    fin_cases i <;> fin_cases j
    · change star (X 0 0) = X 0 0
      rw [hX00, star_mul', star_star]
      ring
    · change star (X 1 0) = X 0 1
      rw [hX11, hX00, star_neg, star_mul', star_star, hOff']
      ring
    · change star (X 0 1) = X 1 0
      rw [hX00, hX11, hOff', star_neg, star_mul', star_star]
      ring
    · change star (X 1 1) = X 1 1
      rw [hX11, star_neg, star_mul', star_star]
      ring
  have hYh : Y.IsHermitian := by
    have hy : Y = (E 0 0 - E 1 1) - X := eq_sub_of_add_eq' hZ
    rw [hy]
    have he₀ : (E 0 0).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    have he₁ : (E 1 1).IsHermitian := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
    exact (he₀.sub he₁).sub hXh
  have hFstar (Z : CMatrix Qubit Qubit) : F Zᴴ = (F Z)ᴴ := by
    simp only [F, A, B, C, D, LinearMap.add_apply, LinearMap.sub_apply,
      Matrix.conjTranspose_add, Matrix.conjTranspose_sub, qubitConj_adjoint]
  have hFone : F 1 = 0 := by
    simp [F, A, B, C, D, r3QubitConj, mul_eq_one_comm.mp hW₀, mul_eq_one_comm.mp hW₁,
      mul_eq_one_comm.mp hW₂, mul_eq_one_comm.mp hW₃]
  have hF := conj_linear_combination_eq_zero F hFstar hFone U hU
    (hUnz 0 0) (hUnz 0 1) hF0 hF1
  have hTX : T X = 0 := by
    simp only [X, Matrix.sub_mul, Matrix.smul_mul, map_sub, map_smul, ht₀, ht₁, smul_zero, sub_self]
  have hRY : R Y = 0 := by
    simp only [Y, Matrix.sub_mul, Matrix.smul_mul, map_sub, map_smul, hr₀, hr₁, smul_zero, sub_self]
  have hNe : X 0 1 ≠ 0 := by
    rw [hX00]
    exact mul_ne_zero (hUnz 0 0) (star_ne_zero.mpr (hUnz 1 0))
  exact r3_3B3_T4_localB_rigidity_nonreal_tests W₀ W₁ W₂ W₃ hW₀ hW₁ hW₂ hW₃ γ hγ
    X Y hXh hYh hZ hNe (hF X) (hF Y) hTX hRY

/-- The six local-B equations for an arbitrary unit phase determine a single
conjugation in the nonmonomial relative frame case. -/
theorem r3_3B3_T4_localB_rigidity_of_nonmonomial
    (W₀ W₁ W₂ W₃ U : CMatrix Qubit Qubit)
    (hW₀ : W₀ᴴ * W₀ = 1) (hW₁ : W₁ᴴ * W₁ = 1)
    (hW₂ : W₂ᴴ * W₂ = 1) (hW₃ : W₃ᴴ * W₃ = 1)
    (hU : Uᴴ * U = 1) (hUnz : ∀ i j, U i j ≠ 0)
    (γ : ℂ) (hγ : γ * star γ = 1) :
    let A := r3QubitConj W₀
    let B := r3QubitConj W₁
    let C := r3QubitConj W₂
    let D := r3QubitConj W₃
    let F := A - B + C - D
    let T := (A - C) + γ • (B - D)
    let R := (A - C) - γ • (B - D)
    F (E 0 1) = 0 → F (r3QubitConj U (E 0 1)) = 0 →
    T (E 0 0 * Uᴴ) = 0 → T (E 1 1 * Uᴴ) = 0 →
    R (E 0 1 * Uᴴ) = 0 → R (E 1 0 * Uᴴ) = 0 →
    A = B ∧ A = C ∧ A = D := by
  intro A B C D F T R hF₀ hF₁ hT₀ hT₁ hR₀ hR₁
  by_cases hReal : γ = star γ
  · have hSq : (γ - 1) * (γ + 1) = 0 := by
      rw [← hReal] at hγ
      linear_combination hγ
    rcases mul_eq_zero.mp hSq with hPos | hNeg
    · have hγ₁ := sub_eq_zero.mp hPos
      have hT : A + B - C - D = T := by simp only [T, hγ₁, one_smul]; abel
      have hR : A - B - C + D = R := by simp only [R, hγ₁, one_smul]; abel
      exact r3_3B3_T4_localB_rigidity_gamma_one W₀ W₁ W₂ W₃ U hW₀ hW₁ hW₂ hW₃ hU hUnz
        hF₀ hF₁ (by rwa [hT]) (by rwa [hR])
    · have hγ₁ := eq_neg_of_add_eq_zero_left hNeg
      have hF : A - D + C - B = F := by dsimp only [F]; abel
      have hSmul : γ • (B - D) = -(B - D) := by
        rw [hγ₁]
        exact neg_one_smul ℂ (B - D)
      have hT : A + D - C - B = T := by
        change _ = (A - C) + γ • (B - D)
        rw [hSmul]
        abel
      have hR : A - D - C + B = R := by
        change _ = (A - C) - γ • (B - D)
        rw [hSmul]
        abel
      obtain ⟨hAD, hAC, hAB⟩ := r3_3B3_T4_localB_rigidity_gamma_one W₀ W₃ W₂ W₁ U
        hW₀ hW₃ hW₂ hW₁ hU hUnz (by rwa [hF]) (by rwa [hF]) (by rwa [hT]) (by rwa [hR])
      exact ⟨hAB, hAC, hAD⟩
  · exact r3_3B3_T4_localB_rigidity_nonreal W₀ W₁ W₂ W₃ U hW₀ hW₁ hW₂ hW₃ hU hUnz
      γ hReal hF₀ hF₁ hT₀ hT₁ hR₀ hR₁

private lemma qubit_outer_matrix_unit
    (A B : CMatrix Qubit Qubit) (x y i j : Qubit) :
    (A * E x y * Bᴴ) i j = A i x * star (B j y) := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single y]
  · rw [Finset.sum_eq_single x]
    · simp
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [Ne.symm hk]
  · simp

/-- The four-term cross-readout equations force a common transported B frame
up to scalar phase in the nonmonomial relative frame case. -/
theorem r3_3B3_T4_localB_rigidity_of_cross_readouts
    (L : Path → CMatrix Qubit Qubit)
    (hL : ∀ p, (L p)ᴴ * L p = 1)
    (VB : Qubit → CMatrix Qubit Qubit)
    (hVB : ∀ a, (VB a)ᴴ * VB a = 1)
    (γ : ℂ) (hγ : γ * star γ = 1)
    (hUnz : ∀ i j, ((VB 0)ᴴ * VB 1) i j ≠ 0)
    (hCross : ∀ q q' : Path, q ≠ q' → ∀ i j : Qubit,
      ∑ p : Path, t4Phase γ q p * star (t4Phase γ q' p) *
        ((L p * VB q.1) i q.2 * star ((L p * VB q'.1) j q'.2)) = 0) :
    ∀ p : Path, r3QubitConj (L p * VB 0) = r3QubitConj (L (0, 0) * VB 0) := by
  let G (p : Path) := L p * VB 0
  let U := (VB 0)ᴴ * VB 1
  have hG (p : Path) : (G p)ᴴ * G p = 1 := by
    simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L p)ᴴ (L p), hL p, Matrix.one_mul, hVB 0]
  have hUr₀ : VB 0 * (VB 0)ᴴ = 1 := mul_eq_one_comm.mp (hVB 0)
  have hU : Uᴴ * U = 1 := by
    simp only [U, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (VB 0) (VB 0)ᴴ, hUr₀, Matrix.one_mul, hVB 1]
  have hGU (p : Path) : G p * U = L p * VB 1 := by
    simp only [G, U, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (VB 0) (VB 0)ᴴ, hUr₀, Matrix.one_mul]
  let A := r3QubitConj (G (0, 0))
  let B := r3QubitConj (G (0, 1))
  let C := r3QubitConj (G (1, 0))
  let D := r3QubitConj (G (1, 1))
  let F := A - B + C - D
  let T := (A - C) + star γ • (B - D)
  let R := (A - C) - star γ • (B - D)
  have hWeightStar : star γ * γ = 1 := by rwa [mul_comm]
  have hF₀ : F (E 0 1) = 0 := by
    ext i j
    have he := hCross (0, 0) (0, 1) (by decide) i j
    simp only [F, A, B, C, D, LinearMap.add_apply, LinearMap.sub_apply, Matrix.add_apply,
      Matrix.sub_apply, Matrix.zero_apply, r3QubitConj, LinearMap.coe_mk, AddHom.coe_mk,
      qubit_outer_matrix_unit, G]
    rw [sum_path_entries] at he
    norm_num [t4Phase] at he
    simp only [Complex.star_def]
    linear_combination he
  have hBoth (p : Path) (i j : Qubit) :
      (r3QubitConj (G p) (r3QubitConj U (E 0 1))) i j =
        (L p * VB 1) i 0 * star ((L p * VB 1) j 1) := by
    rw [← qubitConj_product, hGU]
    exact qubit_outer_matrix_unit (L p * VB 1) (L p * VB 1) 0 1 i j
  have hF₁ : F (r3QubitConj U (E 0 1)) = 0 := by
    ext i j
    have he := hCross (1, 0) (1, 1) (by decide) i j
    simp only [F, A, B, C, D, LinearMap.add_apply, LinearMap.sub_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.zero_apply, hBoth]
    rw [sum_path_entries] at he
    norm_num [t4Phase, neg_mul, mul_neg] at he
    simp only [Complex.star_def]
    have hPhase : γ * (starRingEnd ℂ) γ = 1 := hγ
    linear_combination he +
      ((L (0, 1) * VB 1) i 0 * (starRingEnd ℂ) ((L (0, 1) * VB 1) j 1) +
       (L (1, 1) * VB 1) i 0 * (starRingEnd ℂ) ((L (1, 1) * VB 1) j 1)) * hPhase
  have hEdge (p : Path) (x y i j : Qubit) :
      (r3QubitConj (G p) (E x y * Uᴴ)) i j =
        (L p * VB 0) i x * star ((L p * VB 1) j y) := by
    have he : G p * (E x y * Uᴴ) * (G p)ᴴ = G p * E x y * (G p * U)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    change (G p * (E x y * Uᴴ) * (G p)ᴴ) i j = _
    rw [he, hGU, qubit_outer_matrix_unit]
  have hBinary (x : Qubit) : x = 0 ∨ x = 1 := by
    fin_cases x <;> decide
  have hT (x : Qubit) : T (E x x * Uᴴ) = 0 := by
    ext i j
    have he := hCross (0, x) (1, x) (fun h => zero_ne_one (congrArg Prod.fst h)) i j
    rw [sum_path_entries] at he
    simp only [T, A, B, C, D, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hEdge]
    rcases hBinary x with rfl | rfl <;>
      norm_num [t4Phase, neg_mul, mul_neg] at he <;>
      simp only [Complex.star_def] <;>
      linear_combination he
  have hR (x : Qubit) : R (E x (1 - x) * Uᴴ) = 0 := by
    ext i j
    have he := hCross (0, x) (1, 1 - x) (fun h => zero_ne_one (congrArg Prod.fst h)) i j
    rw [sum_path_entries] at he
    simp only [R, A, B, C, D, LinearMap.sub_apply, LinearMap.smul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply, hEdge]
    rcases hBinary x with rfl | rfl <;>
      norm_num [t4Phase, neg_mul, mul_neg] at he <;>
      simp only [Complex.star_def, show (1 - (0 : Qubit)) = 1 by decide,
        show (1 - (1 : Qubit)) = 0 by decide] <;>
      linear_combination he
  have hUnitStar : star γ * star (star γ) = 1 := by simpa only [star_star] using hWeightStar
  obtain ⟨hAB, hAC, hAD⟩ := r3_3B3_T4_localB_rigidity_of_nonmonomial
    _ _ _ _ U (hG (0, 0)) (hG (0, 1)) (hG (1, 0)) (hG (1, 1)) hU hUnz
    (star γ) hUnitStar hF₀ hF₁ (hT 0) (hT 1) (hR 0) (hR 1)
  rintro ⟨a, b⟩
  fin_cases a <;> fin_cases b
  · rfl
  · exact hAB.symm
  · exact hAC.symm
  · exact hAD.symm

end T4Conjugation

section TypeOne

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- A local site-A block composed with a Type 1 column changes its sole output
label and conjugates its readout by a local qubit unitary. -/
theorem r3_3B3_step_siteA_T1_local (ctx : QuantumContext B)
    (w : List (LocalLetter B)) (u m n : Qubit × B)
    (U : CMatrix Path Path) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hPPT : (Classification.partialTranspose (U * ctx.ω.matrix * Uᴴ)).PosSemidef)
    (hCol : ∀ p q k, localCircuit w (p, k) (q, u) = if k = m then U p q else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (V : CMatrix Qubit Qubit)
    (hVl : Vᴴ * V = 1) (hVr : V * Vᴴ = 1)
    (hg : ∀ b k a, g (b, k) (a, m) = if k = n then V b a else 0) :
    Is3B3T1 ctx (w ++ [.siteA g]) u := by
  let K : CMatrix Path Path := V ⊗ₖ (1 : CMatrix Qubit Qubit)
  have hKl : Kᴴ * K = 1 := by
    simp [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVl]
  have hKr : K * Kᴴ = 1 := by
    simp [K, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hVr]
  refine ⟨n, K * U, ?_, ?_, ?_, ?_⟩
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Kᴴ K, hKl, Matrix.one_mul, hUl]
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U Uᴴ, hUr, Matrix.one_mul, hKr]
  · have h := partialTranspose_conj_local_posSemidef V 1 _ hPPT
    simpa only [K, Matrix.conjTranspose_mul, Matrix.mul_assoc] using h
  · rintro ⟨a, b⟩ q k
    simp only [localCircuit_append, localCircuit, LocalLetter.toMatrix, Matrix.one_mul,
      Matrix.mul_apply]
    rw [Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit × B)]
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    simp only [localLiftA_apply, hCol]
    by_cases hk : k = n
    · subst k
      simp only [ite_true]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single m]
      · simp [hg, K, Matrix.kroneckerMap_apply, Matrix.one_apply]
      · intro l _ hl
        simp [hl]
      · simp
    · rw [if_neg hk]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : l = m
      · subst l
        simp [hg, hk]
      · simp [hl]

private lemma siteA_mul_entry_witness {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (W : CMatrix (Whole M) (Whole M))
    {a b : Qubit} {k u : M} {p : Path}
    (h : (localLiftA g * W) ((a, b), k) (p, u) ≠ 0) :
    ∃ (x : Qubit) (l : M), g (a, k) (x, l) ≠ 0 ∧ W ((x, b), l) (p, u) ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨⟨x, y⟩, l⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [localLiftA_apply] at hterm
  have hby : b = y := by
    by_contra hne
    simp [hne] at hterm
  subst y
  simp only [ite_true, one_mul] at hterm
  exact ⟨x, l, left_ne_zero_of_mul hterm, right_ne_zero_of_mul hterm⟩

/-- The Type 1 column in the forward off-diagonal step. A split can share its
output labels with the other input of the split pair. Those two contributions
have orthogonal site-A support. -/
theorem r3_3B3_gw_offdiag_fwd2_T1
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v : Qubit × B) (huv : u ≠ v) (hT1 : Is3B3T1 ctx w u) :
    let V := localLiftA g * localCircuit w
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  let W := localCircuit w
  let V := localLiftA g * W
  let Φ := partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ)
  change Φ = 0
  have hWG : W ∈ ctx.G := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hWG).2
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp
    (HeadlineShadowGQuantumB2GraphDispatch.localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨m, U, _, hUr, _, hCol⟩ := hT1
  have huTarget {a b : Qubit} {k : Qubit × B} {p : Path}
      (h : W ((a, b), k) (p, u) ≠ 0) : k = m := by
    by_contra hne
    exact h (by simp [W, hCol, hne])
  have hvTarget {a b : Qubit} {k : Qubit × B} {p : Path}
      (h : W ((a, b), k) (p, v) ≠ 0) : k ≠ m := by
    intro he
    subst k
    exact h (r3_3B3_T1_row_sat W hWr u m U hUr hCol (a, b) p v huv.symm)
  have hSupport : ∃ P : CMatrix Path Path, P.IsHermitian ∧ P * Φ = Φ ∧ Φ * P = 0 := by
    by_cases hm : m ∈ S
    · obtain ⟨j, c, n₀, n₁, φ₀, φ₁, ψ₀, ψ₁, hj, _, hn, hφ₀, hφ₁, hψ₀, hψ₁, _,
        h₀, h₁, hj₀, hj₁⟩ := hSplit.2 m hm
      have hSat := (r3_3B2_g_row_sat g hgr S hSplit).2 m hm j c n₀ n₁
        φ₀ φ₁ ψ₀ ψ₁ hj hn hφ₀ hφ₁ hψ₀ hψ₁ h₀ h₁ hj₀ hj₁
      apply r3_3B2_offdiag_proj_of_supp ctx.ω.matrix V u v c
      intro k a b x y a' b' x' y' hU hV
      obtain ⟨d, r, hgd, hWd⟩ := siteA_mul_entry_witness g W hU
      obtain ⟨d', r', hgd', hWd'⟩ := siteA_mul_entry_witness g W hV
      have hr := huTarget hWd
      subst r
      have hA : a = c ∧ (k = n₀ ∨ k = n₁) := by
        fin_cases d
        · have h := (show a = c ∧ k = n₀ by simpa [h₀, phase_ne_zero hφ₀] using hgd)
          exact ⟨h.1, Or.inl h.2⟩
        · have h := (show a = c ∧ k = n₁ by simpa [h₁, phase_ne_zero hφ₁] using hgd)
          exact ⟨h.1, Or.inr h.2⟩
      have hr' : r' = j := by
        by_contra h
        exact hgd' (hSat a' d' k r' hA.2 (hvTarget hWd') h)
      subst r'
      refine ⟨hA.1, ?_⟩
      by_contra h
      fin_cases d' <;> simp [hj₀, hj₁, h] at hgd'
    · obtain ⟨n, V₀, _, hV₀r, hLocal⟩ := hSplit.1 m hm
      have hSat := (r3_3B2_g_row_sat g hgr S hSplit).1 m hm n V₀ hV₀r hLocal
      apply r3_3B2_offdiag_zero_of_disj ctx.ω.matrix V u v
      intro k
      by_cases hk : k = n
      · subst k
        right
        intro a b x y
        by_contra hz
        obtain ⟨d, r, hgd, hWd⟩ := siteA_mul_entry_witness g W hz
        exact hgd (hSat a d r (hvTarget hWd))
      · left
        intro a b x y
        by_contra hz
        obtain ⟨d, r, hgd, hWd⟩ := siteA_mul_entry_witness g W hz
        have hr := huTarget hWd
        subst r
        exact hgd (by simp [hLocal, hk])
  obtain ⟨P, hP, hPL, hPR⟩ := hSupport
  exact r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern V
    (ctx.hG_mul _ hg _ hWG) u v huv P hP hPL hPR

end TypeOne

section SwapReadout

open SixBirdsQGGR.Verdict.HeadlineShadowGDecision

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma swap_partialTraceRight {M : Type*} [Fintype M]
    (X : CMatrix (Whole M) (Whole M)) :
    partialTraceRight (swapWholeMatrix X) = swapPathMatrix (partialTraceRight X) := by
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp [partialTraceRight, swapPathMatrix, swapWholeMatrix, swapWholeEquiv]

private lemma swap_matter_readout (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (X : CMatrix (Qubit × B) (Qubit × B)) :
    partialTraceRight (swapWholeMatrix W * (ctx.swap.ω.matrix ⊗ₖ X) * (swapWholeMatrix W)ᴴ) =
      swapPathMatrix (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ)) := by
  have hX : ctx.swap.ω.matrix ⊗ₖ X = swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) := rfl
  rw [hX, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul,
    swap_partialTraceRight]

/-- The strict kernel equations retain their mediator labels under exchanging
the matter sites. -/
theorem r3_3B3_shadowKernel_swap (ctx : QuantumContext B) (X : CMatrix (Qubit × B) (Qubit × B)) :
    InQuantumShadowKernel ctx.swap.ω.matrix ctx.swap.T X ↔ InQuantumShadowKernel ctx.ω.matrix ctx.T X := by
  have hDiag (j : Qubit × B) :
      Matrix.trace (compressedEffect ctx.swap.ω.matrix ctx.swap.T j * X) =
        Matrix.trace (compressedEffect ctx.ω.matrix ctx.T j * X) := by
    rw [compressedEffect_trace_eq_diag_sum, compressedEffect_trace_eq_diag_sum]
    change (∑ q : Path, (swapWholeMatrix ctx.T * (ctx.swap.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix ctx.T)ᴴ) (q,j) (q,j)) = _
    have hX : ctx.swap.ω.matrix ⊗ₖ X = swapWholeMatrix (ctx.ω.matrix ⊗ₖ X) := rfl
    rw [hX, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, ← swapWholeMatrix_mul]
    exact Equiv.sum_comp (Equiv.prodComm Qubit Qubit)
      (fun q => (ctx.T * (ctx.ω.matrix ⊗ₖ X) * ctx.Tᴴ) (q,j) (q,j))
  constructor
  · intro h
    exact ⟨fun j => (hDiag j).symm.trans (h.1 j), h.2⟩
  · intro h
    exact ⟨fun j => (hDiag j).trans (h.1 j), h.2⟩

private theorem t2B_partner_support
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (u : Qubit × B) (hT2 : Is3B3T2B ctx w u) :
    ∃ v ≠ u,
      (let V := localLiftA g * localCircuit w
       partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0) ∧
      ∀ t, t ≠ u → t ≠ v → ∀ k,
        (∃ a b p, localCircuit w ((a,b),k) (p,u) ≠ 0) →
        ∀ a b p, localCircuit w ((a,b),k) (p,t) = 0 := by
  let w' := w.map LocalLetter.swap
  let W := localCircuit w
  let W' := localCircuit w'
  have hWs : W' = swapWholeMatrix W := (localCircuit_swap w).symm
  have hWG : W' ∈ ctx.swap.G := by
    change swapWholeMatrix W' ∈ ctx.G
    rw [hWs, swapWholeMatrix_involutive]
    exact localCircuit_mem_G_of_3B3 ctx w hMem
  have hg' : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  have hk' (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  change Is3B3T2A ctx.swap w' u at hT2
  obtain ⟨m₀, m₁, v, U, V₀, L₀, L₁, hm, hv, hUl, hUr, _, hVr, hL₀, hL₁,
    _, _, _, hU, hV, _, _, _⟩ := hT2
  let L (k : Qubit × B) : Matrix Qubit Path ℂ := if k = m₀ then L₀ else if k = m₁ then L₁ else 0
  let R (k : Qubit × B) : Matrix Qubit Path ℂ :=
    if k = m₀ then V₀ * L₀ else if k = m₁ then -(V₀ * L₁) else 0
  have hLP (a b : Qubit) (k : Qubit × B) (p : Path) :
      W' ((a,b),k) (p,u) = U a 0 * L k b p := by
    rcases p with ⟨x,y⟩
    rw [show W' ((a,b),k) ((x,y),u) = _ from hU a b x y k]
    by_cases hk : k = m₀
    · simp [L, hk]
    · by_cases hk' : k = m₁ <;> simp [L, hk, hk', hm.symm]
  have hRP (a b : Qubit) (k : Qubit × B) (p : Path) :
      W' ((a,b),k) (p,v) = U a (1 - 0) * R k b p := by
    rcases p with ⟨x,y⟩
    rw [show W' ((a,b),k) ((x,y),v) = _ from hV a b x y k]
    by_cases hk : k = m₀
    · simp [R, hk]
    · by_cases hk' : k = m₁ <;> simp [R, hk, hk', hm.symm]
  have hZero := r3_3B3_siteB_offdiag_zero_of_orthogonal_A ctx.swap H hH hDiag hNe hk' g
    W' hg' hWG u v hv.symm U hUl 0 L R hLP hRP
  change partialTraceRight ((localLiftB g * W') * (ctx.swap.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) *
    (localLiftB g * W')ᴴ) = 0 at hZero
  rw [hWs, ← localLiftA_swap, ← swapWholeMatrix_mul, swap_matter_readout] at hZero
  have hz := congrArg swapPathMatrix hZero
  rw [swapPathMatrix_involutive] at hz
  have hZ : swapPathMatrix (0 : CMatrix Path Path) = 0 := rfl
  rw [hZ] at hz
  refine ⟨v, hv, hz, fun t htu htv k hk a b p => ?_⟩
  obtain ⟨a', b', ⟨x,y⟩, hNonzero⟩ := hk
  have hK : k = m₀ ∨ k = m₁ := by
    by_contra! hNot
    apply hNonzero
    have he := hU b' a' y x k
    simpa [w', ← localCircuit_swap w, swapWholeMatrix, swapWholeEquiv, hNot.1, hNot.2] using he
  have hWr : W' * W'ᴴ = 1 := (ctx.swap.hG_unit W' hWG).2
  obtain ⟨d,e⟩ := p
  rcases hK with hkm | hkm
  · rw [hkm]
    have he := r3_3B3_T2A_row_sat W' hWr u v m₀ hv U V₀ hUr hVr L₀ hL₀ 1 (by simp)
      (fun a b ⟨x,y⟩ => by simpa using hU a b x y m₀)
      (fun a b ⟨x,y⟩ => by simpa using hV a b x y m₀) b a (e,d) t htu htv
    simpa [W', w', W, ← localCircuit_swap w, swapWholeMatrix, swapWholeEquiv] using he
  · rw [hkm]
    have he := r3_3B3_T2A_row_sat W' hWr u v m₁ hv U V₀ hUr hVr L₁ hL₁ (-1) (by simp)
      (fun a b ⟨x,y⟩ => by simpa [hm.symm] using hU a b x y m₁)
      (fun a b ⟨x,y⟩ => by simpa [hm.symm] using hV a b x y m₁) b a (e,d) t htu htv
    simpa [W', w', W, ← localCircuit_swap w, swapWholeMatrix, swapWholeEquiv] using he

/-- Every site-A append kills the off-diagonal response between the two
partners of a Type 2B block, including when the gate splits either label. -/
theorem r3_3B3_gw_offdiag_fwd2_T2B_partner
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (u : Qubit × B) (hT2 : Is3B3T2B ctx w u) :
    ∃ v ≠ u,
      let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  obtain ⟨v, hv, hZero, _⟩ := t2B_partner_support ctx H hH hDiag hNe hKern w hMem g hg u hT2
  exact ⟨v, hv, hZero⟩

end SwapReadout

section TypeTwoA

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem siteA_cross_zero_of_saturated_block
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWG : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v : Qubit × B) (huv : u ≠ v) (R : Set (Qubit × B)) (c : Qubit)
    (hLeft : ∀ r a b p, W ((a,b),r) (p,u) ≠ 0 → r ∈ R)
    (hRight : ∀ r a b p, W ((a,b),r) (p,v) ≠ 0 → r ∉ R)
    (hCommon : ∀ r ∈ R, r ∈ S → ∀ j ∉ R,
      (∃ a k x y, g (a,k) (x,r) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,r) ≠ 0 → a = c) :
    let V := localLiftA g * W
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  let V := localLiftA g * W
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp
    (HeadlineShadowGQuantumB2GraphDispatch.localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  obtain ⟨P, hP, hPL, hPR⟩ := r3_3B2_offdiag_proj_of_supp ctx.ω.matrix V u v c
    (by
      intro k a b x y a' b' x' y' hV hV'
      obtain ⟨d, r, hgd, hWd⟩ := siteA_mul_entry_witness g W hV
      obtain ⟨d', r', hgd', hWd'⟩ := siteA_mul_entry_witness g W hV'
      have hr := hLeft r d b (x,y) hWd
      have hr' := hRight r' d' b' (x',y') hWd'
      have hrr' : r' ≠ r := fun h => hr' (h.symm ▸ hr)
      by_cases hs : r ∈ S
      · obtain ⟨j, cu, n₀, n₁, φ₀, φ₁, ψ₀, ψ₁, hj, _, hn, hφ₀, hφ₁, hψ₀, hψ₁, _,
          h₀, h₁, hj₀, hj₁⟩ := hSplit.2 r hs
        have hSat := (r3_3B2_g_row_sat g hgr S hSplit).2 r hs j cu n₀ n₁
          φ₀ φ₁ ψ₀ ψ₁ hj hn hφ₀ hφ₁ hψ₀ hψ₁ h₀ h₁ hj₀ hj₁
        have hA : a = cu ∧ (k = n₀ ∨ k = n₁) := by
          fin_cases d
          · have he := (show a = cu ∧ k = n₀ by simpa [h₀, phase_ne_zero hφ₀] using hgd)
            exact ⟨he.1, Or.inl he.2⟩
          · have he := (show a = cu ∧ k = n₁ by simpa [h₁, phase_ne_zero hφ₁] using hgd)
            exact ⟨he.1, Or.inr he.2⟩
        have hjr' : r' = j := by
          by_contra h
          exact hgd' (hSat a' d' k r' hA.2 hrr' h)
        subst r'
        have ha' : a' = 1 - cu := by
          by_contra h
          fin_cases d' <;> simp [hj₀, hj₁, h] at hgd'
        have ha := hCommon r hr hs j hr' ⟨a,k,d,d',hgd,by simpa only [hA.1, ← ha'] using hgd'⟩ a k d hgd
        exact ⟨ha, by rw [← ha, hA.1, ha']⟩
      · exfalso
        obtain ⟨n, U, _, hUr, hLocal⟩ := hSplit.1 r hs
        have hk : k = n := by
          by_contra h
          exact hgd (by simp [hLocal, h])
        subst k
        exact hgd' ((r3_3B2_g_row_sat g hgr S hSplit).1 r hs n U hUr hLocal a' d' r' hrr'))
  exact r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern V
    (ctx.hG_mul _ hg _ hWG) u v huv P hP hPL hPR

private theorem siteB_cross_zero_of_saturated_block
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWG : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v : Qubit × B) (huv : u ≠ v) (R : Set (Qubit × B)) (c : Qubit)
    (hLeft : ∀ r a b p, W ((a,b),r) (p,u) ≠ 0 → r ∈ R)
    (hRight : ∀ r a b p, W ((a,b),r) (p,v) ≠ 0 → r ∉ R)
    (hCommon : ∀ r ∈ R, r ∈ S → ∀ j ∉ R,
      (∃ b k x y, g (b,k) (x,r) ≠ 0 ∧ g (1-b,k) (y,j) ≠ 0) →
      ∀ b k x, g (b,k) (x,r) ≠ 0 → b = c) :
    let V := localLiftB g * W
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  have hWs : swapWholeMatrix W ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix W) ∈ ctx.G
    simpa only [swapWholeMatrix_involutive] using hWG
  have hgs : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]
  have hz := siteA_cross_zero_of_saturated_block ctx.swap H hH hDiag hNe
    (fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)) (swapWholeMatrix W) hWs
    g hgs S hSplit u v huv R c (fun r a b ⟨x,y⟩ h => hLeft r b a (y,x) h)
    (fun r a b ⟨x,y⟩ h => hRight r b a (y,x) h) hCommon
  dsimp only at hz
  rw [← localLiftB_swap, ← swapWholeMatrix_mul, swap_matter_readout] at hz
  have he := congrArg swapPathMatrix hz
  rw [swapPathMatrix_involutive] at he
  exact he

/-- On a Type 2B column a site-A split kills the partner response as well
as all exterior responses when the exterior crossings use one A output. -/
theorem r3_3B3_gw_offdiag_fwd2_T2B_of_boundary_output
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT2 : Is3B3T2B ctx w u)
    (c : Qubit)
    (hCommon : ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c) :
    ∀ v ≠ u,
      let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  obtain ⟨p, _, hZero, hOutside⟩ := t2B_partner_support ctx H hH hDiag hNe hKern w hMem g hg u hT2
  intro v hv
  by_cases he : v = p
  · simpa only [he] using hZero
  let R : Set (Qubit × B) := {r | ∃ a b p, localCircuit w ((a,b),r) (p,u) ≠ 0}
  have hWG := localCircuit_mem_G_of_3B3 ctx w hMem
  refine siteA_cross_zero_of_saturated_block ctx H hH hDiag hNe hKern (localCircuit w) hWG
    g hg S hSplit u v hv.symm R c (fun r a b q he => ⟨a,b,q,he⟩)
    (fun r a b q he hr => he (hOutside v hv ‹v ≠ p› r hr a b q)) ?_
  intro m hm hs j hj hLink a k x he
  exact hCommon m hs hm j (fun a b q => not_not.mp (fun hn => hj ⟨a,b,q,hn⟩)) hLink a k x he

/-- Only split crossings from the reached labels to the exterior need a common output qubit. -/
theorem r3_3B3_gw_offdiag_fwd2_T2A_of_boundary_output
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT2 : Is3B3T2A ctx w u)
    (c : Qubit)
    (hCommon : ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a, b), m) (p, u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c) :
    let V := localLiftA g * localCircuit w
    ∃ partner : Qubit × B, ∀ v : Qubit × B, v ≠ u → v ≠ partner →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  let W := localCircuit w
  have hWG : W ∈ ctx.G := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hWG).2
  obtain ⟨m₀, m₁, partner, UA, V₀, L₀, L₁, hm, hup, hUAl, hUAr, _, hV₀r, hL₀r, hL₁r,
    _, _, _, hWu, hWp, _, _, _⟩ := hT2
  refine ⟨partner, fun v hvu hvp => ?_⟩
  have hOutside (a b : Qubit) (r : Qubit × B) (p : Path)
      (h : W ((a, b), r) (p, v) ≠ 0) : r ≠ m₀ ∧ r ≠ m₁ := by
    constructor
    · intro he
      subst r
      exact h (r3_3B3_T2A_row_sat W hWr u partner m₀ hup UA V₀ hUAr hV₀r L₀ hL₀r
        1 (by simp)
        (fun a' b' ⟨x, y⟩ => by simpa using hWu a' b' x y m₀)
        (fun a' b' ⟨x, y⟩ => by simpa using hWp a' b' x y m₀) a b p v hvu hvp)
    · intro he
      subst r
      exact h (r3_3B3_T2A_row_sat W hWr u partner m₁ hup UA V₀ hUAr hV₀r L₁ hL₁r
        (-1) (by simp)
        (fun a' b' ⟨x, y⟩ => by simpa [hm.symm] using hWu a' b' x y m₁)
        (fun a' b' ⟨x, y⟩ => by simpa [hm.symm] using hWp a' b' x y m₁) a b p v hvu hvp)
  let R : Set (Qubit × B) := {m₀, m₁}
  have hSupport (r : Qubit × B) (hr : r ∉ R) (a b : Qubit) (p : Path) :
      W ((a,b),r) (p,u) = 0 := by
    rcases p with ⟨x,y⟩
    have hn : r ≠ m₀ ∧ r ≠ m₁ := by simpa [R] using hr
    simp [W, hWu, hn.1, hn.2]
  refine siteA_cross_zero_of_saturated_block ctx H hH hDiag hNe hKern W hWG g hg S hSplit
    u v hvu.symm R c (fun r a b p he => by_contra fun hr => he (hSupport r hr a b p))
    (fun r a b p he => by simpa [R] using hOutside a b r p he) ?_
  intro r hrR hr j hj hLink a k x he
  have hTouch (m : Qubit × B) (hm : m ∈ R) : ∃ a b p, W ((a,b),m) (p,u) ≠ 0 := by
    have hCol := column_has_entry UA hUAl 0
    obtain ⟨a', ha'⟩ := hCol
    have hRow (L : Matrix Qubit Path ℂ) (hL : L * Lᴴ = 1) : ∃ p, L 0 p ≠ 0 := by
      by_contra! hz
      have h00 := congrFun (congrFun hL 0) 0
      simp [Matrix.mul_apply, hz] at h00
    change m = m₀ ∨ m = m₁ at hm
    rcases hm with rfl | rfl
    · obtain ⟨⟨x',y'⟩, hL⟩ := hRow L₀ hL₀r
      exact ⟨a', 0, (x',y'), by simpa [W, hWu] using mul_ne_zero ha' hL⟩
    · obtain ⟨⟨x',y'⟩, hL⟩ := hRow L₁ hL₁r
      exact ⟨a', 0, (x',y'), by simpa [W, hWu, hm.symm] using mul_ne_zero ha' hL⟩
  exact hCommon r hr (hTouch r hrR) j (hSupport j hj) hLink a k x he

/-- The Type 2A degree bound when the split inputs reached by its first
column use a common output qubit. In particular, the condition holds when
the appended gate splits at most one of the two reached labels. -/
theorem r3_3B3_gw_offdiag_fwd2_T2A_of_common_output
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT2 : Is3B3T2A ctx w u)
    (c : Qubit)
    (hCommon : ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a, b), m) (p, u) ≠ 0) →
      ∀ a k x, g (a, k) (x, m) ≠ 0 → a = c) :
    let V := localLiftA g * localCircuit w
    ∃ partner : Qubit × B, ∀ v : Qubit × B, v ≠ u → v ≠ partner →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  exact r3_3B3_gw_offdiag_fwd2_T2A_of_boundary_output ctx H hH hDiag hNe hKern w hMem
    g hg S hSplit u hT2 c (fun m hm hu _ _ _ => hCommon m hm hu)


/-- A site-B split cannot pair the two targets of a Type 2A block with
identity relative B frame. The forward response retains the nonzero trace
of one leg in a single B output color, while its A vectors are orthogonal. -/
theorem r3_3B3_T2A_siteB_no_self_pair_of_identity
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWG : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G)
    (u v m₀ m₁ n₀ n₁ : Qubit × B) (huv : u ≠ v) (hm : m₀ ≠ m₁) (hn : n₀ ≠ n₁)
    (U : CMatrix Qubit Qubit) (hUl : Uᴴ * U = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ)
    (hU : ∀ a b k p, W ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hV : ∀ a b k p, W ((a,b),k) (p,v) = if k = m₀ then U a 1 * L₀ b p
      else if k = m₁ then -(U a 1 * L₁ b p) else 0)
    (c : Qubit) (φ ψ : Qubit → ℂ) (hφ : ∀ d, φ d * star (φ d) = 1)
    (hG₀ : ∀ b k d, g (b,k) (d,m₀) =
      if b = c ∧ k = (if d = 0 then n₀ else n₁) then φ d else 0)
    (hG₁ : ∀ b k d, g (b,k) (d,m₁) =
      if b = 1 - c ∧ k = (if d = 0 then n₀ else n₁) then ψ d else 0) : False := by
  let L (k : Qubit × B) := if k = m₀ then L₀ else if k = m₁ then L₁ else 0
  let R (k : Qubit × B) := if k = m₀ then L₀ else if k = m₁ then -L₁ else 0
  have hL (a b : Qubit) (k : Qubit × B) (p : Path) : W ((a,b),k) (p,u) = U a 0 * L k b p := by
    rw [hU]
    by_cases hk : k = m₀ <;> by_cases hj : k = m₁ <;> simp [L, hk, hj, hm.symm]
  have hR (a b : Qubit) (k : Qubit × B) (p : Path) :
      W ((a,b),k) (p,v) = U a (1 - 0) * R k b p := by
    rw [hV]
    by_cases hk : k = m₀ <;> by_cases hj : k = m₁ <;> simp [R, hk, hj, hm.symm]
  let V := localLiftB g * W
  have hZero := r3_3B3_siteB_offdiag_zero_of_orthogonal_A ctx H hH hDiag hNe hKern
    g W hg hWG u v huv U hUl 0 L R hL hR
  change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 at hZero
  let n (d : Qubit) := if d = 0 then n₀ else n₁
  have hnI : Function.Injective n := by
    intro d d' he
    fin_cases d <;> fin_cases d'
    · rfl
    · exact (hn he).elim
    · exact (hn he.symm).elim
    · rfl
  have hc : c ≠ 1 - c := by fin_cases c <;> decide
  have hEntry (x : Qubit × B) (J : (Qubit × B) → Matrix Qubit Path ℂ) (z a : Qubit)
      (hJ₀ : J m₀ = L₀) (hJ : ∀ k, k ≠ m₀ → k ≠ m₁ → J k = 0)
      (hF : ∀ t b k p, W ((t,b),k) (p,x) = U t z * J k b p)
      (k : Qubit × B) (p : Path) :
      V ((a,c),k) (p,x) = ∑ d : Qubit, if k = n d then φ d * U a z * L₀ d p else 0 := by
    simp only [V, Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit × B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftB_apply]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, one_mul, hF]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single m₀]
      · rw [hG₀, hJ₀]
        by_cases he : k = n d <;> simp [n, he, mul_assoc]
      · intro r _ hr
        by_cases he : r = m₁
        · subst r
          rw [hG₁]
          simp [hc]
        · simp [hJ r hr he]
      · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hEu (a : Qubit) (k : Qubit × B) (p : Path) :=
    hEntry u L 0 a (by simp [L]) (fun k hk hj => by simp [L, hk, hj]) hL k p
  have hEv (a : Qubit) (k : Qubit × B) (p : Path) :=
    hEntry v R 1 a (by simp [R]) (fun k hk hj => by simp [R, hk, hj])
      (fun a b k p => by simpa only [sub_zero] using hR a b k p) k p
  have hAt (a : Qubit) (d : Qubit) (p : Path) :
      V ((a,c),n d) (p,u) = φ d * U a 0 * L₀ d p ∧
      V ((a,c),n d) (p,v) = φ d * U a 1 * L₀ d p := by
    rw [hEu, hEv]
    have hne (t : Qubit) (ht : t ≠ d) : n d ≠ n t := fun h => ht (hnI h.symm)
    have hSum (z : Qubit) : (∑ t : Qubit, if n d = n t then φ t * U a z * L₀ t p else 0) =
        φ d * U a z * L₀ d p := by
      rw [Finset.sum_eq_single d]
      · simp
      · intro t _ ht
        simp [hne t ht]
      · simp
    exact ⟨hSum 0, hSum 1⟩
  obtain ⟨a, ha⟩ := column_has_entry U hUl 0
  obtain ⟨a', ha'⟩ := column_has_entry U hUl 1
  let S (k : Qubit × B) : ℂ :=
    ((Matrix.of fun p q : Path => V (p,k) (q,u)) * ctx.ω.matrix *
      (Matrix.of fun p q : Path => V (p,k) (q,v))ᴴ) (a,c) (a',c)
  have hRead : ∑ k, S k = 0 := by
    rw [single_input_block_sum] at hZero
    simpa only [Matrix.sum_apply, Matrix.zero_apply, S] using congrFun (congrFun hZero (a,c)) (a',c)
  have hOut (k : Qubit × B) (hk : ∀ d, k ≠ n d) : S k = 0 := by
    have hzu (p : Path) : V ((a,c),k) (p,u) = 0 := by simp [hEu, hk]
    simp [S, Matrix.mul_apply, hzu]
  have hCalc (d : Qubit) :
      S (n d) = U a 0 * star (U a' 1) * (L₀ * ctx.ω.matrix * L₀ᴴ) d d := by
    simp only [S, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, star_mul',
      (hAt _ d _).1, (hAt _ d _).2, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    linear_combination (U a 0 * star (U a' 1) * L₀ d j * ctx.ω.matrix j i * star (L₀ d i)) * hφ d
  have hSum : ∑ k, S k = ∑ d : Qubit, S (n d) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image n)),
      Finset.sum_image (fun i _ j _ h => hnI h)]
    intro k _ hk
    exact hOut k (fun d he => hk (Finset.mem_image.mpr ⟨d, Finset.mem_univ _, he.symm⟩))
  have hTrace0 : Matrix.trace (L₀ * ctx.ω.matrix * L₀ᴴ) = 0 := by
    rw [hSum] at hRead
    simp_rw [hCalc, ← Finset.mul_sum] at hRead
    exact (mul_eq_zero.mp hRead).resolve_left (mul_ne_zero ha (star_ne_zero.mpr ha'))
  have hTotal : Matrix.trace (L₀ * ctx.ω.matrix * L₀ᴴ) + Matrix.trace (L₁ * ctx.ω.matrix * L₁ᴴ) = 1 := by
    rw [Matrix.trace_mul_cycle L₀, Matrix.trace_mul_cycle L₁, ← Matrix.trace_add,
      ← Matrix.add_mul, hComp, Matrix.one_mul, ctx.ω.trace_one]
  rw [← hEq, hTrace0, add_zero] at hTotal
  exact zero_ne_one hTotal

end TypeTwoA

section TypeFourReadout

/-- Removing the common site-A vectors from a vanishing Type 4 cross response
leaves an exact sum of the four local-B contributions. The vectors may be in
different B frames on different targets. -/
theorem r3_3B3_T4_cross_readout_zero {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (m Q : Path → M) (hm : Function.Injective m)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (v : Path → Path → Qubit → ℂ) (φ : Path → Path → ℂ) (Ψ : CMatrix Path Path)
    (hWeight : ∀ p : Path, (∑ i : Path, ∑ j : Path, Ψ p i * ω i j * star (Ψ p j)) = 1 / 4)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      W ((a, b), m p) (r, Q q) = U a q.1 * v q p b * φ q p * Ψ p r)
    (hOut : ∀ q : Path, ∀ k : M, (∀ p, k ≠ m p) → ∀ a b : Qubit, ∀ r : Path,
      W ((a, b), k) (r, Q q) = 0)
    (q q' : Path)
    (hZero : partialTraceRight (W * (ω ⊗ₖ Matrix.single (Q q) (Q q') (1 : ℂ)) * Wᴴ) = 0) :
    ∀ b b' : Qubit, ∑ p : Path, φ q p * star (φ q' p) * (v q p b * star (v q' p b')) = 0 := by
  intro b b'
  obtain ⟨a, ha⟩ := column_has_entry U hU q.1
  obtain ⟨a', ha'⟩ := column_has_entry U hU q'.1
  let K (s : Path) (k : M) : CMatrix Path Path :=
    Matrix.of fun p r : Path => W (p, k) (r, Q s)
  let F (k : M) := K q k * ω * (K q' k)ᴴ
  have hF0 (k : M) (hk : ∀ p, k ≠ m p) : F k = 0 := by
    have hK : K q k = 0 := by
      ext ⟨x, y⟩ r
      exact hOut q k hk x y r
    simp [F, hK]
  have hSum : (∑ k : M, F k) = ∑ p : Path, F (m p) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image m))]
    · exact Finset.sum_image (fun x _ y _ he => hm he)
    · intro k _ hk
      exact hF0 k (fun p hp => hk (Finset.mem_image.mpr ⟨p, Finset.mem_univ p, hp.symm⟩))
  have hTerm (p : Path) :
      F (m p) (a, b) (a', b') =
        (1 / 4 : ℂ) * (U a q.1 * star (U a' q'.1)) *
          (φ q p * star (φ q' p) * (v q p b * star (v q' p b'))) := by
    have hp := hWeight p
    rw [Finset.sum_comm] at hp
    rw [← hp]
    simp only [F, K, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, hIn,
      star_mul', Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  rw [single_input_block_sum] at hZero
  change (∑ k : M, F k) = 0 at hZero
  rw [hSum] at hZero
  have he := congrFun (congrFun hZero (a, b)) (a', b')
  change (∑ p : Path, F (m p)) (a, b) (a', b') = 0 at he
  simp only [Matrix.sum_apply, hTerm, ← Finset.mul_sum] at he
  exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero ha (star_ne_zero.mpr ha')))

/-- Four nonzero, pairwise orthogonal row spaces in the four-dimensional
target-label space are lines. Choosing the frame at (p₀) absorbs the
remaining freedom into a new unit-modulus, orthogonal phase matrix. -/
theorem r3_3B3_T4_refactor_cross_readouts
    (v : Path → Path → Qubit → ℂ) (φ : Path → Path → ℂ) (p₀ : Path)
    (hNorm : ∀ q p, ∑ b : Qubit, v q p b * star (v q p b) = 1)
    (hPhase : ∀ q p, φ q p * star (φ q p) = 1)
    (hCross : ∀ q q' : Path, q ≠ q' → ∀ b b' : Qubit,
      ∑ p : Path, φ q p * star (φ q' p) * (v q p b * star (v q' p b')) = 0) :
    ∃ θ : Path → Path → ℂ,
      (∀ q p, θ q p * star (θ q p) = 1) ∧
      (∀ q q', ∑ p, θ q p * star (θ q' p) = if q = q' then 4 else 0) ∧
      ∀ q p b, φ q p * v q p b = θ q p * v q p₀ b := by
  have hHas (q : Path) : ∃ b, v q p₀ b ≠ 0 := by
    by_contra! h
    have hz := hNorm q p₀
    simp [h] at hz
  choose c hc using hHas
  let G (b : Qubit) : CMatrix Path Path := fun q p => φ q p * v q p b
  let F : CMatrix Path Path := fun q p => G (c q) q p
  have hF₀ (q : Path) : F q p₀ ≠ 0 := mul_ne_zero (phase_ne_zero (hPhase q p₀)) (hc q)
  have hCrossG (b : Qubit) (q q' : Path) (h : q ≠ q') :
      (G b * Fᴴ) q q' = 0 := by
    rw [Matrix.mul_apply]
    calc
      _ = ∑ p : Path, φ q p * star (φ q' p) * (v q p b * star (v q' p (c q'))) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        simp only [F, G, Matrix.conjTranspose_apply, star_mul']
        ring
      _ = 0 := hCross q q' h b (c q')
  let δ (q : Path) := (F * Fᴴ) q q
  have hFF : F * Fᴴ = Matrix.diagonal δ := by
    ext q q'
    by_cases he : q = q'
    · subst q'
      simp [δ]
    · rw [Matrix.diagonal_apply_ne _ he]
      exact hCrossG (c q) q q' he
  have hδ (q : Path) : δ q ≠ 0 := by
    intro h
    have hRe := congrArg Complex.re h
    simp only [δ, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum,
      Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.zero_re] at hRe
    have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun p _ => Complex.normSq_nonneg (F q p))).mp hRe p₀ (Finset.mem_univ p₀)
    exact hF₀ q (Complex.normSq_eq_zero.mp hz)
  let D : CMatrix Path Path := Matrix.diagonal (fun q => (δ q)⁻¹)
  have hRight : F * (Fᴴ * D) = 1 := by
    rw [← Matrix.mul_assoc, hFF]
    simp only [D, Matrix.diagonal_mul_diagonal, funext (fun q => mul_inv_cancel₀ (hδ q)),
      Matrix.diagonal_one]
  have hLeft := mul_eq_one_comm.mp hRight
  let θ (q p : Path) := F q p / v q p₀ (c q)
  have hFactor (q p : Path) (b : Qubit) : G b q p = θ q p * v q p₀ b := by
    let t := (G b * Fᴴ) q q * (δ q)⁻¹
    have hDg : G b * Fᴴ = Matrix.diagonal (fun r => (G b * Fᴴ) r r) := by
      ext r s
      by_cases hrs : r = s
      · subst s
        simp
      · rw [Matrix.diagonal_apply_ne _ hrs]
        exact hCrossG b r s hrs
    have hEq : G b = ((G b * Fᴴ) * D) * F := by
      calc
        _ = G b * ((Fᴴ * D) * F) := by rw [hLeft, Matrix.mul_one]
        _ = _ := by simp only [Matrix.mul_assoc]
    have hEntry (p : Path) : G b q p = t * F q p := by
      conv_lhs => rw [hEq]
      rw [hDg]
      simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul, t]
    have ht : t * φ q p₀ * v q p₀ (c q) = φ q p₀ * v q p₀ b := by
      have he := hEntry p₀
      dsimp only [G, F] at he
      rw [mul_assoc]
      exact he.symm
    have ht' : t * v q p₀ (c q) = v q p₀ b := by
      apply mul_left_cancel₀ (phase_ne_zero (hPhase q p₀))
      calc
        _ = t * φ q p₀ * v q p₀ (c q) := by ring
        _ = _ := ht
    rw [hEntry]
    dsimp only [θ]
    field_simp [hc q]
    linear_combination F q p * ht'
  have hUnit (q p : Path) : θ q p * star (θ q p) = 1 := by
    have hEval (b : Qubit) :
        G b q p * star (G b q p) = (φ q p * star (φ q p)) * (v q p b * star (v q p b)) := by
      simp only [G, star_mul']
      ring
    have hEval' (b : Qubit) :
        G b q p * star (G b q p) = (θ q p * star (θ q p)) * (v q p₀ b * star (v q p₀ b)) := by
      rw [hFactor, star_mul']
      ring
    calc
      θ q p * star (θ q p) = ∑ b : Qubit, G b q p * star (G b q p) := by
        simp only [hEval', ← Finset.mul_sum, hNorm, mul_one]
      _ = 1 := by simp only [hEval, hPhase, one_mul, hNorm]
  refine ⟨θ, hUnit, ?_, hFactor⟩
  intro q q'
  by_cases he : q = q'
  · subst q'
    rw [if_pos rfl]
    calc
      _ = ∑ p : Path, (1 : ℂ) := Finset.sum_congr rfl fun p _ => hUnit q p
      _ = 4 := by rw [sum_path_entries]; norm_num
  · rw [if_neg he]
    have h := hCross q q' he (c q) (c q')
    have hTerm (p : Path) :
        φ q p * star (φ q' p) * (v q p (c q) * star (v q' p (c q'))) =
          (θ q p * star (θ q' p)) * (v q p₀ (c q) * star (v q' p₀ (c q'))) := by
      calc
        _ = G (c q) q p * star (G (c q') q' p) := by
          simp only [G, star_mul']
          ring
        _ = _ := by
          rw [hFactor, hFactor, star_mul']
          ring
    simp only [hTerm, ← Finset.sum_mul] at h
    exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (hc q) (star_ne_zero.mpr (hc q')))

end TypeFourReadout

section TypeFourA

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private lemma siteA_mul_fixed_B {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (W : CMatrix (Whole M) (Whole M))
    (u : M) (x : Qubit → ℂ) (F : M → Matrix Qubit Path ℂ)
    (h : ∀ a' b' k p, W ((a', b'), k) (p, u) = F k a' p * x b') :
    ∃ F' : M → Matrix Qubit Path ℂ,
      ∀ a' b' k p, (localLiftA g * W) ((a', b'), k) (p, u) = F' k a' p * x b' := by
  refine ⟨fun k a' p => ∑ t : Qubit, ∑ l : M, g (a', k) (t, l) * F l t p, ?_⟩
  intro a' b' k p
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, localLiftA_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Finset.sum_eq_single b']
  · simp only [ite_true, one_mul, h]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

omit [Nonempty B] in
private lemma t4_fixed_B_column
    (w : List (LocalLetter B)) (m Q : Path → Qubit × B) (hm : Function.Injective m)
    (UA : CMatrix Qubit Qubit) (VB : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), m p) (r, Q q) = UA a q.1 * VB q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Qubit × B), (∀ p, k ≠ m p) → ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a, b), k) (r, Q q) = 0)
    (q : Path) :
    ∃ F : (Qubit × B) → Matrix Qubit Path ℂ,
      ∀ a b k r, localCircuit w ((a, b), k) (r, Q q) = F k a r * VB q.1 b q.2 := by
  let F : (Qubit × B) → Matrix Qubit Path ℂ := fun k a' r =>
    if h : ∃ p : Path, k = m p then UA a' q.1 * φ q h.choose * Ψ h.choose r else 0
  refine ⟨F, fun a' b' k r => ?_⟩
  obtain ⟨a, b⟩ := r
  by_cases h : ∃ p : Path, k = m p
  · obtain ⟨p, rfl⟩ := h
    have hex : ∃ s : Path, m p = m s := ⟨p, rfl⟩
    have hp : hex.choose = p := hm hex.choose_spec.symm
    simp only [F, dif_pos hex, hp, hIn]
    ring
  · rw [hOut q k (fun p hp => h ⟨p, hp⟩) a' b' (a, b)]
    rw [show F k a' (a, b) = 0 by exact dif_neg h, zero_mul]

/-- The Type 4A column keeps its B vector after an arbitrary site-A letter,
including a split at a label reached by a nonmonomial A frame. -/
theorem r3_3B3_T4AGen_siteA_basis_fixed_B
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u : Qubit × B)
    (hT4 : Is3B3T4AGen ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftA g * localCircuit w
    ∃ (σ : CMatrix Qubit Qubit) (x : Qubit → ℂ), σ.PosSemidef ∧
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ) =
        σ ⊗ₖ Matrix.vecMulVec x (star x) := by
  dsimp only
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, _, hQu, _, _, _, _, _, _, _, _, hIn, hOut⟩ := hT4
  obtain ⟨F, hF⟩ := t4_fixed_B_column w m Q hm UA VB Ψ φ hIn hOut (0,0)
  rw [hQu] at hF
  obtain ⟨F', hF'⟩ := siteA_mul_fixed_B g (localCircuit w) u (fun b' => VB 0 b' 0) F hF
  let V := localLiftA g * localCircuit w
  let σ (k : Qubit × B) := F' k * ctx.ω.matrix * (F' k)ᴴ
  let x : Qubit → ℂ := fun b' => VB 0 b' 0
  refine ⟨∑ k, σ k, x, Matrix.posSemidef_sum _ (fun k _ =>
    ctx.ω.positive.mul_mul_conjTranspose_same (F' k)), ?_⟩
  rw [single_input_block_sum]
  ext ⟨a, b⟩ ⟨a', b'⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [σ, Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, hF',
    star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change F' k a j * x b * ctx.ω.matrix j i * (star (F' k a' i) * star (x b')) =
    F' k a j * ctx.ω.matrix j i * star (F' k a' i) * (x b * star (x b'))
  ring

/-- The Type 4A column keeps its B vector after an arbitrary site-A letter,
including a split at a label reached by a nonmonomial A frame. -/
theorem r3_3B3_T4A_siteA_basis_fixed_B
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u : Qubit × B)
    (hT4 : Is3B3T4A ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftA g * localCircuit w
    ∃ (σ : CMatrix Qubit Qubit) (x : Qubit → ℂ), σ.PosSemidef ∧
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ) =
        σ ⊗ₖ Matrix.vecMulVec x (star x) :=
  r3_3B3_T4AGen_siteA_basis_fixed_B ctx w u (r3_3B3_T4AGen_of_T4A ctx w u hT4) g

/-- The B-fixed readout after a site-A append is PPT on each Type 4A basis
input. -/
theorem r3_3B3_T4AGen_siteA_basis_ppt
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u : Qubit × B)
    (hT4 : Is3B3T4AGen ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  dsimp only
  obtain ⟨σ, x, hσ, hOut⟩ := r3_3B3_T4AGen_siteA_basis_fixed_B ctx w u hT4 g
  rw [hOut]
  have hx : (Matrix.vecMulVec x (star x)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star x
  have hPT : Classification.partialTranspose (σ ⊗ₖ Matrix.vecMulVec x (star x)) =
      σ ⊗ₖ (Matrix.vecMulVec x (star x))ᵀ := rfl
  rw [hPT]
  exact Matrix.PosSemidef.kronecker hσ hx.transpose

/-- The B-fixed readout after a site-A append is PPT on each Type 4A basis
input. -/
theorem r3_3B3_T4A_siteA_basis_ppt
    (ctx : QuantumContext B) (w : List (LocalLetter B)) (u : Qubit × B)
    (hT4 : Is3B3T4A ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef :=
  r3_3B3_T4AGen_siteA_basis_ppt ctx w u (r3_3B3_T4AGen_of_T4A ctx w u hT4) g

private lemma siteB_mul_entry_witness {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (W : CMatrix (Whole M) (Whole M))
    {a b : Qubit} {k u : M} {p : Path}
    (h : (localLiftB g * W) ((a, b), k) (p, u) ≠ 0) :
    ∃ (x : Qubit) (l : M), g (b, k) (x, l) ≠ 0 ∧ W ((a, x), l) (p, u) ≠ 0 := by
  rw [Matrix.mul_apply] at h
  obtain ⟨⟨⟨x, y⟩, l⟩, _, hterm⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [localLiftB_apply] at hterm
  have hax : a = x := by
    by_contra hne
    simp [hne] at hterm
  subst x
  simp only [ite_true, one_mul] at hterm
  exact ⟨y, l, left_ne_zero_of_mul hterm, right_ne_zero_of_mul hterm⟩

private lemma siteB_mul_at_local_row {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (W : CMatrix (Whole M) (Whole M))
    (m n : M) (L : CMatrix Qubit Qubit)
    (hCol : ∀ b x, g (b, n) (x, m) = L b x)
    (hRow : ∀ b x l, l ≠ m → g (b, n) (x, l) = 0)
    (a b : Qubit) (r : Path) (u : M) :
    (localLiftB g * W) ((a, b), n) (r, u) =
      ∑ x : Qubit, L b x * W ((a, x), m) (r, u) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, localLiftB_apply]
  rw [Finset.sum_eq_single a]
  · simp only [ite_true, one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single m]
    · rw [hCol]
    · intro l _ hl
      rw [hRow b x l hl, zero_mul]
    · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

private theorem t4_localB_transport {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M))
    (g : CMatrix (Qubit × M) (Qubit × M)) (hGr : g * gᴴ = 1)
    (S : Set M) (hSplit : IsR3SplitOrLocal g S)
    (m Q : Path → M) (hm : Function.Injective m) (hLocal : ∀ p, m p ∉ S)
    (UA : CMatrix Qubit Qubit)
    (VB : Qubit → CMatrix Qubit Qubit) (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hW_in : ∀ q p : Path, ∀ a' b' a b : Qubit,
      W ((a', b'), m p) ((a, b), Q q) =
        UA a' q.1 * VB q.1 b' q.2 * φ q p * Ψ p (a, b))
    (hW_out : ∀ (q : Path) (k : M), (∀ p : Path, k ≠ m p) → ∀ a' b' a b : Qubit,
      W ((a', b'), k) ((a, b), Q q) = 0) :
    ∃ (n : Path → M) (L : Path → CMatrix Qubit Qubit),
      Function.Injective n ∧
      (∀ p, (L p)ᴴ * L p = 1 ∧ L p * (L p)ᴴ = 1) ∧
      (∀ p b k x, g (b, k) (x, m p) = if k = n p then L p b x else 0) ∧
      (∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
        (localLiftB g * W) ((a, b), n p) (r, Q q) =
          UA a q.1 * (L p * VB q.1) b q.2 * φ q p * Ψ p r) ∧
      (∀ q : Path, ∀ k : M, (∀ p, k ≠ n p) → ∀ a b : Qubit, ∀ r : Path,
        (localLiftB g * W) ((a, b), k) (r, Q q) = 0) := by
  have hChoose (p : Path) := hSplit.1 (m p) (hLocal p)
  choose n L hLl hLr hL using hChoose
  have hSat (p : Path) :=
    (r3_3B2_g_row_sat g hGr S hSplit).1 (m p) (hLocal p) (n p) (L p) (hLr p) (hL p)
  have hn : Function.Injective n := by
    intro p q hpq
    by_contra hne
    obtain ⟨b, hb⟩ := column_has_entry (L q) (hLl q) 0
    have hz := hSat p b 0 (m q) (fun he => hne (hm he).symm)
    rw [hpq, hL q, if_pos rfl] at hz
    exact hb hz
  let V := localLiftB g * W
  let v (q p : Path) (b : Qubit) := (L p * VB q.1) b q.2
  have hV (q p : Path) (a b : Qubit) (r : Path) :
      V ((a, b), n p) (r, Q q) = UA a q.1 * v q p b * φ q p * Ψ p r := by
    rcases r with ⟨x, y⟩
    have hGCol (b' x' : Qubit) : g (b', n p) (x', m p) = L p b' x' := by simp [hL]
    rw [show V = localLiftB g * W by rfl, siteB_mul_at_local_row g W (m p) (n p) (L p) hGCol (hSat p)]
    simp only [hW_in, v, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun d _ => ?_
    ring
  have hVout (q : Path) (k : M) (hk : ∀ p, k ≠ n p) (a b : Qubit) (r : Path) :
      V ((a, b), k) (r, Q q) = 0 := by
    rcases r with ⟨x, y⟩
    by_contra h
    obtain ⟨d, l, hgd, hWd⟩ := siteB_mul_entry_witness g W h
    have hl : ∃ p, l = m p := by
      by_contra! hl
      exact hWd (hW_out q l hl a d x y)
    obtain ⟨p, rfl⟩ := hl
    exact hgd (by rw [hL p, if_neg (hk p)])
  exact ⟨n, L, hn, fun p => ⟨hLl p, hLr p⟩, hL, hV, hVout⟩

/-- With local site-B transport on a Type 4A rectangle, every vanishing
cross response gives its four-term equation in the transported B vectors. -/
theorem r3_3B3_T4A_localB_cross_readout_zero {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (g : CMatrix (Qubit × M) (Qubit × M)) (hGr : g * gᴴ = 1)
    (S : Set M) (hSplit : IsR3SplitOrLocal g S)
    (m Q : Path → M) (hm : Function.Injective m) (hLocal : ∀ p, m p ∉ S)
    (UA : CMatrix Qubit Qubit) (hUAl : UAᴴ * UA = 1)
    (VB : Qubit → CMatrix Qubit Qubit) (Ψ : CMatrix Path Path) (γ : ℂ)
    (hWeight : ∀ p : Path, (∑ i : Path, ∑ j : Path, Ψ p i * ω i j * star (Ψ p j)) = 1 / 4)
    (hW_in : ∀ q p : Path, ∀ a' b' a b : Qubit,
      W ((a', b'), m p) ((a, b), Q q) =
        UA a' q.1 * VB q.1 b' q.2 * t4Phase γ q p * Ψ p (a, b))
    (hW_out : ∀ (q : Path) (k : M), (∀ p : Path, k ≠ m p) → ∀ a' b' a b : Qubit,
      W ((a', b'), k) ((a, b), Q q) = 0) :
    ∃ (n : Path → M) (L : Path → CMatrix Qubit Qubit),
      Function.Injective n ∧
      (∀ p, (L p)ᴴ * L p = 1 ∧ L p * (L p)ᴴ = 1) ∧
      (∀ p b k x, g (b, k) (x, m p) = if k = n p then L p b x else 0) ∧
      ∀ q q' : Path,
        let V := localLiftB g * W
        partialTraceRight (V * (ω ⊗ₖ Matrix.single (Q q) (Q q') (1 : ℂ)) * Vᴴ) = 0 →
        ∀ b b' : Qubit, ∑ p : Path, t4Phase γ q p * star (t4Phase γ q' p) *
          ((L p * VB q.1) b q.2 * star ((L p * VB q'.1) b' q'.2)) = 0 := by
  obtain ⟨n, L, hn, hL, hForm, hV, hVout⟩ :=
    t4_localB_transport W g hGr S hSplit m Q hm hLocal UA VB Ψ (t4Phase γ) hW_in hW_out
  refine ⟨n, L, hn, hL, hForm, fun q q' hZero => ?_⟩
  exact r3_3B3_T4_cross_readout_zero ω (localLiftB g * W) n Q hn UA hUAl
    (fun q p b => (L p * VB q.1) b q.2) (t4Phase γ) Ψ hWeight hV hVout q q' hZero

/-- Rigidity of the actual local-B blocks of a Type 4A rectangle when its
cross responses vanish and the relative B frame is nonmonomial. -/
theorem r3_3B3_T4_localB_rigidity {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M))
    (g : CMatrix (Qubit × M) (Qubit × M)) (hGr : g * gᴴ = 1)
    (S : Set M) (hSplit : IsR3SplitOrLocal g S)
    (m Q : Path → M) (hm : Function.Injective m) (hLocal : ∀ p, m p ∉ S)
    (UA : CMatrix Qubit Qubit) (hUAl : UAᴴ * UA = 1)
    (VB : Qubit → CMatrix Qubit Qubit) (hVBl : ∀ a, (VB a)ᴴ * VB a = 1)
    (Ψ : CMatrix Path Path) (γ : ℂ) (hγ : γ * star γ = 1)
    (hNonmonomial : ∀ i j, ((VB 0)ᴴ * VB 1) i j ≠ 0)
    (hWeight : ∀ p : Path, (∑ i : Path, ∑ j : Path, Ψ p i * ω i j * star (Ψ p j)) = 1 / 4)
    (hW_in : ∀ q p : Path, ∀ a' b' a b : Qubit,
      W ((a', b'), m p) ((a, b), Q q) =
        UA a' q.1 * VB q.1 b' q.2 * t4Phase γ q p * Ψ p (a, b))
    (hW_out : ∀ (q : Path) (k : M), (∀ p : Path, k ≠ m p) → ∀ a' b' a b : Qubit,
      W ((a', b'), k) ((a, b), Q q) = 0)
    (hOff : ∀ q q' : Path, q ≠ q' →
      let V := localLiftB g * W
      partialTraceRight (V * (ω ⊗ₖ Matrix.single (Q q) (Q q') (1 : ℂ)) * Vᴴ) = 0) :
    ∃ (n : Path → M) (L : Path → CMatrix Qubit Qubit),
      Function.Injective n ∧
      (∀ p, (L p)ᴴ * L p = 1 ∧ L p * (L p)ᴴ = 1) ∧
      (∀ p b k x, g (b, k) (x, m p) = if k = n p then L p b x else 0) ∧
      ∀ p, r3QubitConj (L p * VB 0) = r3QubitConj (L (0, 0) * VB 0) := by
  obtain ⟨n, L, hn, hL, hForm, hCross⟩ := r3_3B3_T4A_localB_cross_readout_zero
    ω W g hGr S hSplit m Q hm hLocal UA hUAl VB Ψ γ hWeight hW_in hW_out
  refine ⟨n, L, hn, hL, hForm, ?_⟩
  exact r3_3B3_T4_localB_rigidity_of_cross_readouts L (fun p => (hL p).1) VB hVBl γ hγ
    hNonmonomial (fun q q' hne => hCross q q' (hOff q q' hne))

private lemma t4_row_sat {M : Type*} [Fintype M] [DecidableEq M]
    (W : CMatrix (Whole M) (Whole M)) (hWr : W * Wᴴ = 1)
    (m Q : Path → M) (hQInj : Function.Injective Q)
    (UA : CMatrix Qubit Qubit) (hUAr : UA * UAᴴ = 1)
    (VB : Qubit → CMatrix Qubit Qubit) (hVBr : ∀ a0, VB a0 * (VB a0)ᴴ = 1)
    (Ψ : CMatrix Path Path) (hΨr : Ψ * Ψᴴ = 1) (φ : Path → Path → ℂ) (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hW_in : ∀ q p a' b' a b, W ((a', b'), m p) ((a, b), Q q) =
      UA a' q.1 * VB q.1 b' q.2 * φ q p * Ψ p (a, b))
    (p : Path) (a' b' : Qubit) (r : Path) (v : M) (hv : ∀ q : Path, v ≠ Q q) :
    W ((a', b'), m p) (r, v) = 0 := by
  have hRow := congrFun (congrFun hWr ((a', b'), m p)) ((a', b'), m p)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow
  have hSumQ : ∑ q : Path, ∑ x : Path, W ((a', b'), m p) (x, Q q) * star (W ((a', b'), m p) (x, Q q)) = 1 := by
    have hIn : ∀ q : Path, ∑ x : Path, W ((a', b'), m p) (x, Q q) * star (W ((a', b'), m p) (x, Q q)) =
        (UA a' q.1 * star (UA a' q.1)) * (VB q.1 b' q.2 * star (VB q.1 b' q.2)) := fun q => by
      have hΨ1 : ∑ x : Path, Ψ p x * star (Ψ p x) = 1 := by
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨr p) p
      have hPh := hφ q p
      have hF : ∀ x : Path, W ((a', b'), m p) (x, Q q) * star (W ((a', b'), m p) (x, Q q)) =
          ((UA a' q.1 * star (UA a' q.1)) * (VB q.1 b' q.2 * star (VB q.1 b' q.2))) *
          (φ q p * star (φ q p)) * (Ψ p x * star (Ψ p x)) := fun ⟨a, b⟩ => by
        rw [hW_in q p, star_mul', star_mul', star_mul']; ring
      simp_rw [hF, hPh, mul_one, ← Finset.mul_sum, hΨ1, mul_one]
    simp_rw [hIn, Fintype.sum_prod_type]
    have hVB : ∀ a0 : Qubit, ∑ b0 : Qubit, VB a0 b' b0 * star (VB a0 b' b0) = 1 := fun a0 => by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hVBr a0) b') b'
    have hUA : ∑ a0 : Qubit, UA a' a0 * star (UA a' a0) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hUAr a') a'
    simp_rw [← Finset.mul_sum, hVB, mul_one, hUA]
  let S_img : Finset M := Finset.univ.image Q
  have hTot : ∑ s : M, ∑ x : Path, Complex.normSq (W ((a', b'), m p) (x, s)) = 1 := by
    have hRe := congrArg Complex.re hRow
    simp only [Complex.one_re, Complex.star_def, Complex.mul_conj] at hRe
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hRe
    simpa [Complex.re_sum] using hRe
  have hImgSum : ∑ s ∈ S_img, ∑ x : Path, Complex.normSq (W ((a', b'), m p) (x, s)) = 1 := by
    rw [Finset.sum_image (fun x _ y _ h => hQInj h)]
    have hRe := congrArg Complex.re hSumQ
    simp only [Complex.one_re, Complex.star_def, Complex.mul_conj] at hRe
    simpa [Complex.re_sum] using hRe
  have hRest : ∑ s ∈ Finset.univ \ S_img, ∑ x : Path, Complex.normSq (W ((a', b'), m p) (x, s)) = 0 := by
    have hAdd := Finset.sum_sdiff (Finset.subset_univ S_img)
      (f := fun s : M => ∑ x : Path, Complex.normSq (W ((a', b'), m p) (x, s)))
    linarith
  have hv_mem : v ∈ Finset.univ \ S_img := by
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, S_img, not_exists]
    intro q hq; exact hv q hq.symm
  have hv0 := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => Finset.sum_nonneg fun x _ => Complex.normSq_nonneg _)).mp hRest v hv_mem
  exact Complex.normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun x _ => Complex.normSq_nonneg _)).mp hv0 r (Finset.mem_univ _))

omit [Nonempty B] in
private lemma fixed_B_cross_readout
    (ω : CMatrix Path Path) (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u v : Qubit × B) (x y : Qubit → ℂ)
    (L R : (Qubit × B) → Matrix Qubit Path ℂ)
    (hL : ∀ a b k p, W ((a,b),k) (p,u) = L k a p * x b)
    (hR : ∀ a b k p, W ((a,b),k) (p,v) = R k a p * y b) :
    ∃ D : CMatrix Qubit Qubit, ∀ a b a' b',
      partialTraceRight (W * (ω ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) (a,b) (a',b') =
        D a a' * x b * star (y b') := by
  refine ⟨∑ k, L k * ω * (R k)ᴴ, fun a b a' b' => ?_⟩
  rw [single_input_block_sum]
  simp only [Matrix.sum_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.conjTranspose_apply, hL, hR,
    star_mul', Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma right_supports_disjoint (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (C : CMatrix Path Path) (hC : C ≠ 0)
    (s₀ s₁ : ℂ) (D₀ D₁ : CMatrix Qubit Qubit) (x : Qubit → ℂ)
    (h₀ : ∀ a b a' b', s₀ * C (a,b) (a',b') = D₀ a a' * x b * star (U b' 0))
    (h₁ : ∀ a b a' b', s₁ * C (a,b) (a',b') = D₁ a a' * x b * star (U b' 1))
    (hs₀ : s₀ ≠ 0) : s₁ = 0 := by
  by_contra hs₁
  have hOrth : ∑ b : Qubit, star (U b 1) * U b 0 = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU 1) 0
  have hNorm : ∑ b : Qubit, star (U b 0) * U b 0 = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU 0) 0
  have hD (a b a' : Qubit) : s₁ * D₀ a a' * x b = 0 := by
    have he : ∑ b' : Qubit, (s₁ * D₀ a a' * x b) * (star (U b' 0) * U b' 0) =
        ∑ b' : Qubit, (s₀ * D₁ a a' * x b) * (star (U b' 1) * U b' 0) := by
      refine Finset.sum_congr rfl fun b' _ => ?_
      linear_combination -(s₁ * U b' 0) * h₀ a b a' b' + (s₀ * U b' 0) * h₁ a b a' b'
    rwa [← Finset.mul_sum, ← Finset.mul_sum, hNorm, hOrth, mul_one, mul_zero] at he
  apply hC
  ext ⟨a,b⟩ ⟨a',b'⟩
  have hz : D₀ a a' * x b = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left hs₁
    rw [← mul_assoc, hD]
  have he := h₀ a b a' b'
  rw [hz, zero_mul] at he
  exact (mul_eq_zero.mp he).resolve_left hs₀

/-- For a site-A append, a Type 4A rectangle gives at most one remaining
internal edge per column. When all splits that cross to exterior input
labels use a common A output, the same bound holds across the full carrier. -/
theorem r3_3B3_gw_offdiag_fwd2_T4AGen_siteA_of_boundary_output
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT4 : Is3B3T4AGen ctx w u)
    (c : Qubit)
    (hCommon : ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c)
    (C : CMatrix Path Path) (hC : C ≠ 0)
    (hOff : ∀ v : Qubit × B, u ≠ v →
      let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = H v u • C) :
    ∃ p : Qubit × B, ∀ v, v ≠ u → v ≠ p → H v u = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hWG : W ∈ ctx.G := localCircuit_mem_G_of_3B3 ctx w hMem
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ hWG
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hWG).2
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, hUAr, hVB, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4
  have hFixed (q : Path) := t4_fixed_B_column w m Q hm UA VB Ψ φ hIn hOut q
  have hTransport (q : Path) : ∃ F : (Qubit × B) → Matrix Qubit Path ℂ,
      ∀ a b k r, V ((a,b),k) (r, Q q) = F k a r * VB q.1 b q.2 := by
    obtain ⟨F, hF⟩ := hFixed q
    exact siteA_mul_fixed_B g W (Q q) (fun b => VB q.1 b q.2) F hF
  choose F hF using hTransport
  let x : Qubit → ℂ := fun b => VB 0 b 0
  have hF0 : ∀ a b k r, V ((a,b),k) (r,u) = F (0,0) k a r * x b := by
    simpa only [hQu] using hF (0,0)
  have hFactor (q : Path) := fixed_B_cross_readout ctx.ω.matrix V u (Q q) x
    (fun b => VB q.1 b q.2) (F (0,0)) (F q) hF0 (hF q)
  have hne (q : Path) (hq : q ≠ (0,0)) : u ≠ Q q := fun he => hq (hQ (he.symm.trans hQu.symm))
  have h01 : H (Q (0,1)) u = 0 := by
    have hne01 := hne (0,1) (by decide)
    obtain ⟨D, hD⟩ := hFactor (0,1)
    obtain ⟨P, hP, hPL, hPR⟩ := r3_3B3_proj_rank1_B (VB 0) (hVB 0).1 0 _
      ⟨D, fun a b a' b' => by simpa [x] using hD a b a' b'⟩
    have hz := r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern V hVG
      u (Q (0,1)) hne01 P hP hPL hPR
    rw [hOff _ hne01] at hz
    exact (smul_eq_zero.mp hz).resolve_right hC
  have h10_11 (h10 : H (Q (1,0)) u ≠ 0) : H (Q (1,1)) u = 0 := by
    obtain ⟨D₀, hD₀⟩ := hFactor (1,0)
    obtain ⟨D₁, hD₁⟩ := hFactor (1,1)
    rw [hOff _ (hne (1,0) (by decide))] at hD₀
    rw [hOff _ (hne (1,1) (by decide))] at hD₁
    exact right_supports_disjoint (VB 1) (hVB 1).1 C hC _ _ D₀ D₁ x hD₀ hD₁ h10
  have hOutside (v : Qubit × B) (hv : ∀ q, v ≠ Q q) : H v u = 0 := by
    have hvu : v ≠ u := hQu ▸ hv (0,0)
    let R := Set.range m
    have hSup (j : Qubit × B) (hj : j ∉ R) (a b : Qubit) (p : Path) :
        W ((a,b),j) (p,u) = 0 := by
      rw [← hQu]
      exact hOut (0,0) j (fun t ht => hj ⟨t, ht.symm⟩) a b p
    have hz := siteA_cross_zero_of_saturated_block ctx H hH hDiag hNe hKern W hWG g hg
      S hSplit u v hvu.symm R c
      (fun r a b p he => by_contra fun hr => he (hSup r hr a b p))
      (fun r a b p he ⟨t, ht⟩ => by
        subst r
        exact he (t4_row_sat W hWr m Q hQ UA hUAr VB (fun d => (hVB d).2)
          Ψ hΨr φ hφ (fun q p a b x y => hIn q p a b (x,y)) t a b p v hv))
      (by
        intro r hr hs j hj hLink a k d he
        obtain ⟨t, rfl⟩ := hr
        obtain ⟨a', ha'⟩ := column_has_entry UA hUAl 0
        obtain ⟨b', hb'⟩ := column_has_entry (VB 0) (hVB 0).1 0
        have hRow : ∃ p, Ψ t p ≠ 0 := by
          by_contra! hz
          have h00 := congrFun (congrFun hΨr t) t
          simp [Matrix.mul_apply, hz] at h00
        obtain ⟨p, hp⟩ := hRow
        have hEntry : W ((a',b'),m t) (p,u) ≠ 0 := by
          change localCircuit w ((a',b'),m t) (p,u) ≠ 0
          rw [← hQu, hIn]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') (phase_ne_zero (hφ (0,0) t))) hp
        exact hCommon _ hs ⟨a', b', p, hEntry⟩ _ (hSup j hj) hLink a k d he)
    change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 at hz
    rw [hOff _ hvu.symm] at hz
    exact (smul_eq_zero.mp hz).resolve_right hC
  by_cases h10 : H (Q (1,0)) u = 0
  · refine ⟨Q (1,1), fun v hv hp => ?_⟩
    by_cases hq : ∃ q, v = Q q
    · obtain ⟨⟨a,b⟩, rfl⟩ := hq
      fin_cases a <;> fin_cases b
      · exact (hv hQu).elim
      · exact h01
      · exact h10
      · exact (hp rfl).elim
    · exact hOutside v (fun q h => hq ⟨q,h⟩)
  · refine ⟨Q (1,0), fun v hv hp => ?_⟩
    by_cases hq : ∃ q, v = Q q
    · obtain ⟨⟨a,b⟩, rfl⟩ := hq
      fin_cases a <;> fin_cases b
      · exact (hv hQu).elim
      · exact h01
      · exact (hp rfl).elim
      · exact h10_11 h10
    · exact hOutside v (fun q h => hq ⟨q,h⟩)

/-- Orthogonal A support kills the opposite A sectors after any site-B
append. A common B output across exterior splits then gives the degree bound. -/
theorem r3_3B3_gw_offdiag_fwd2_T4AGen_siteB_of_boundary_output
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT4 : Is3B3T4AGen ctx w u)
    (c : Qubit)
    (hCommon : ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ b k x y, g (b,k) (x,m) ≠ 0 ∧ g (1-b,k) (y,j) ≠ 0) →
      ∀ b k x, g (b,k) (x,m) ≠ 0 → b = c) :
    let V := localLiftB g * localCircuit w
    ∃ partner : Qubit × B, ∀ v : Qubit × B, v ≠ u → v ≠ partner →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  dsimp only
  let W := localCircuit w
  let V := localLiftB g * W
  have hWG : W ∈ ctx.G := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr : W * Wᴴ = 1 := (ctx.hG_unit _ hWG).2
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, hUAr, hVB, _, hΨr, hφ, _, _, hIn, hOut⟩ := hT4
  refine ⟨Q (0, 1), fun v hvu hvp => ?_⟩
  by_cases hQv : ∃ q, v = Q q
  · obtain ⟨⟨a, b⟩, rfl⟩ := hQv
    have ha : a = 1 := by
      fin_cases a
      · fin_cases b
        · exact (hvu hQu).elim
        · exact (hvp rfl).elim
      · rfl
    subst a
    obtain ⟨L, hL⟩ := t4_fixed_A_column w m Q hm UA VB Ψ φ (fun q p a b x y => hIn q p a b (x,y)) (fun q k hk a b x y => hOut q k hk a b (x,y)) (0, 0)
    obtain ⟨R, hR⟩ := t4_fixed_A_column w m Q hm UA VB Ψ φ (fun q p a b x y => hIn q p a b (x,y)) (fun q k hk a b x y => hOut q k hk a b (x,y)) (1, b)
    have hR' : ∀ a' b' k p, W ((a', b'), k) (p, Q (1, b)) = UA a' (1 - 0) * R k b' p := hR
    exact r3_3B3_siteB_offdiag_zero_of_orthogonal_A ctx H hH hDiag hNe hKern
      g W hg hWG u (Q (1, b)) hvu.symm UA hUAl 0 L R (by simpa only [hQu] using hL) hR'
  · let R := Set.range m
    have hSup (j : Qubit × B) (hj : j ∉ R) (a b : Qubit) (p : Path) :
        W ((a,b),j) (p,u) = 0 := by
      rw [← hQu]
      exact hOut (0,0) j (fun t ht => hj ⟨t, ht.symm⟩) a b p
    exact siteB_cross_zero_of_saturated_block ctx H hH hDiag hNe hKern W hWG g hg
      S hSplit u v hvu.symm R c
      (fun r a b p he => by_contra fun hr => he (hSup r hr a b p))
      (fun r a b p he ⟨t, ht⟩ => by
        subst r
        exact he (t4_row_sat W hWr m Q hQ UA hUAr VB (fun d => (hVB d).2) Ψ hΨr φ hφ
          (fun q p a b x y => hIn q p a b (x,y)) t a b p v
          (fun q heq => hQv ⟨q,heq⟩)))
      (by
        intro r hr hs j hj hLink a k d he
        obtain ⟨t, rfl⟩ := hr
        obtain ⟨a', ha'⟩ := column_has_entry UA hUAl 0
        obtain ⟨b', hb'⟩ := column_has_entry (VB 0) (hVB 0).1 0
        have hRow : ∃ p, Ψ t p ≠ 0 := by
          by_contra! hz
          have h00 := congrFun (congrFun hΨr t) t
          simp [Matrix.mul_apply, hz] at h00
        obtain ⟨p, hp⟩ := hRow
        have hEntry : localCircuit w ((a',b'),m t) (p,u) ≠ 0 := by
          rw [← hQu, hIn]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha' hb') (phase_ne_zero (hφ (0,0) t))) hp
        exact hCommon _ hs ⟨a', b', p, hEntry⟩ _ (hSup j hj) hLink a k d he)

/-- The Type 4A degree bound for a site-B letter that acts locally on all
output labels of the rectangle. Across the two site-A sectors, the common
orthogonal A frame kills the cross response even for unequal B frames. -/
theorem r3_3B3_gw_offdiag_fwd2_T4AGen_localB
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT4 : Is3B3T4AGen ctx w u)
    (hLocal : ∀ k ∈ S, ∀ a b p, localCircuit w ((a, b), k) (p, u) = 0) :
    let V := localLiftB g * localCircuit w
    ∃ partner : Qubit × B, ∀ v : Qubit × B, v ≠ u → v ≠ partner →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  refine r3_3B3_gw_offdiag_fwd2_T4AGen_siteB_of_boundary_output ctx H hH hDiag hNe hKern
    w hMem g hg S hSplit u hT4 0 ?_
  intro m hm hReach
  obtain ⟨a,b,p,h⟩ := hReach
  exact (h (hLocal m hm a b p)).elim

theorem r3_3B3_gw_offdiag_fwd2_T4A_localB
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (hT4 : Is3B3T4A ctx w u)
    (hLocal : ∀ k ∈ S, ∀ a b p, localCircuit w ((a, b), k) (p, u) = 0) :
    let V := localLiftB g * localCircuit w
    ∃ partner : Qubit × B, ∀ v : Qubit × B, v ≠ u → v ≠ partner →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0 := by
  exact r3_3B3_gw_offdiag_fwd2_T4AGen_localB ctx H hH hDiag hNe hKern w hMem g hg S hSplit
    u (r3_3B3_T4AGen_of_T4A ctx w u hT4) hLocal

/-- A word with only Type 4A columns remains PPT after a mediator-local
site-B letter on the reached labels, for every positive mediator input. -/
theorem r3_3B3_T4A_localB_ppt
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : HeadlineShadowGQuantumB2GraphDispatch.GraphComp H hH)
    (hGe3 : 3 ≤ (HeadlineShadowGQuantumB2GraphDispatch.compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hT4 : ∀ u, Is3B3T4A ctx w u)
    (hLocal : ∀ u k, k ∈ S → ∀ a b p, localCircuit w ((a, b), k) (p, u) = 0)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let V := localLiftB g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftB g * localCircuit w
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  let out (X : CMatrix (Qubit × B) (Qubit × B)) :=
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ X) * Vᴴ)
  change (Classification.partialTranspose (out ρ)).PosSemidef
  have hPinch := (r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3 V hVG
    (fun C _ hC hOff u => by
      obtain ⟨partner, hZero⟩ := r3_3B3_gw_offdiag_fwd2_T4A_localB ctx H hH hDiag hNe hKern
        w hMem g hg S hSplit u (hT4 u) (hLocal u)
      refine ⟨partner, fun v hvu hvp => ?_⟩
      have hz := hZero v hvu hvp
      change out (Matrix.single u v 1) = 0 at hz
      rw [show out (Matrix.single u v 1) = H v u • C from hOff u v hvu.symm] at hz
      exact (smul_eq_zero.mp hz).resolve_right hC)).2
  let f (u : Qubit × B) := out (Matrix.single u u 1)
  have hOut : out ρ = ∑ u, ρ u u • f u := hPinch ρ
  rw [hOut]
  exact ppt_of_weighted_basis_outputs ρ hρ f
    (fun u => r3_3B3_T4A_siteB_basis_ppt ctx w u (hT4 u) g)

/-- A site-B append that is local on the reached labels preserves the
generalized Type 4A matrix table once the forward cross responses vanish. -/
theorem r3_3B3_step_siteB_T4AGen_local (ctx : QuantumContext B) (w : List (LocalLetter B))
    (u : Qubit × B) (hT4 : Is3B3T4AGen ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hGr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hLocal : ∀ k ∈ S, ∀ a b p, localCircuit w ((a, b), k) (p, u) = 0)
    (hZero : ∀ u v : Qubit × B, u ≠ v →
      let V := localLiftB g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0) :
    Is3B3T4AGen ctx (w ++ [.siteB g]) u := by
  obtain ⟨m, Q, UA, VB, Ψ, φ, hm, hQ, hQu, hUAl, hUAr, hVB, hΨl, hΨr, hφ,
    _, hWeight, hIn, hOut⟩ := hT4
  have hLoc (p : Path) : m p ∉ S := by
    intro hs
    obtain ⟨a, ha⟩ := column_has_entry UA hUAl 0
    obtain ⟨b, hb⟩ := column_has_entry (VB 0) (hVB 0).1 0
    have hRow : ∃ r, Ψ p r ≠ 0 := by
      by_contra! he
      have hp := congrFun (congrFun hΨr p) p
      simp [Matrix.mul_apply, he] at hp
    obtain ⟨r, hr⟩ := hRow
    have hv := hLocal (m p) hs a b r
    rw [← hQu, hIn] at hv
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero ha hb) (phase_ne_zero (hφ (0, 0) p))) hr hv
  obtain ⟨n, L, hn, hL, _, hV, hVout⟩ := t4_localB_transport (localCircuit w) g hGr S hSplit
    m Q hm hLoc UA VB Ψ φ (fun q p a b x y => hIn q p a b (x,y))
    (fun q k hk a b x y => hOut q k hk a b (x,y))
  let v (q p : Path) (b : Qubit) := (L p * VB q.1) b q.2
  have hUnit (p : Path) (a : Qubit) : (L p * VB a)ᴴ * (L p * VB a) = 1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (L p)ᴴ (L p), (hL p).1, Matrix.one_mul, (hVB a).1]
  have hNorm (q p : Path) : ∑ b : Qubit, v q p b * star (v q p b) = 1 := by
    have he := congrFun (congrFun (hUnit p q.1) q.2) q.2
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, v, mul_comm] using he
  have hCross (q q' : Path) (hne : q ≠ q') :=
    r3_3B3_T4_cross_readout_zero ctx.ω.matrix (localLiftB g * localCircuit w)
      n Q hn UA hUAl v φ Ψ hWeight hV hVout q q' (hZero _ _ (fun h => hne (hQ h)))
  obtain ⟨θ, hθ, hOrth, hTheta⟩ :=
    r3_3B3_T4_refactor_cross_readouts v φ (0,0) hNorm hφ hCross
  refine ⟨n, Q, UA, fun a => L (0,0) * VB a, Ψ, θ, hn, hQ, hQu, hUAl, hUAr,
    fun a => ⟨hUnit _ a, mul_eq_one_comm.mp (hUnit _ a)⟩, hΨl, hΨr, hθ, hOrth, hWeight, ?_, ?_⟩
  · intro q p a b r
    simp only [localCircuit_append, localCircuit, LocalLetter.toMatrix, Matrix.one_mul]
    rw [hV]
    change UA a q.1 * v q p b * φ q p * Ψ p r = UA a q.1 * v q (0,0) b * θ q p * Ψ p r
    linear_combination (UA a q.1 * Ψ p r) * hTheta q p b
  · intro q k hk a b r
    simpa only [localCircuit_append, localCircuit, LocalLetter.toMatrix, Matrix.one_mul] using
      hVout q k hk a b r

end TypeFourA


section WordReadout

open HeadlineShadowGQuantumB2GraphDispatch

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

/-- The column alternatives for generalized Type 4 words, in both site orders. -/
def Is3B3WordGen (ctx : QuantumContext B) (w : List (LocalLetter B)) : Prop :=
  ∀ u : Qubit × B, Is3B3T1 ctx w u ∨ Is3B3T2A ctx w u ∨ Is3B3T2B ctx w u ∨
    Is3B3T4AGen ctx w u ∨ Is3B3T4AGen ctx.swap (w.map LocalLetter.swap) u

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private lemma map_localLetter_swap_twice (w : List (LocalLetter B)) :
    (w.map LocalLetter.swap).map LocalLetter.swap = w := by
  induction w with
  | nil => rfl
  | cons l w ih =>
    cases l <;> simp only [List.map_cons, LocalLetter.swap, ih]

theorem is3B3WordGen_swap (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hW : Is3B3WordGen ctx w) : Is3B3WordGen ctx.swap (w.map LocalLetter.swap) := by
  have hCtx : ctx.swap.swap = ctx := by cases ctx; rfl
  intro u
  rcases hW u with h | h | h | h | h
  · exact Or.inl (is3B3T1_swap ctx w u h)
  · exact Or.inr (Or.inr (Or.inl (by simpa only [Is3B3T2B, hCtx, map_localLetter_swap_twice] using h)))
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by simpa only [hCtx, map_localLetter_swap_twice] using h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))

theorem r3_3B3_wordGen_of_word2 (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hW : Is3B3Word2 ctx w) : Is3B3WordGen ctx w := by
  intro u
  rcases hW u with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (r3_3B3_T4AGen_of_T4A ctx w u h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (r3_3B3_T4AGen_of_T4A ctx.swap _ u h))))

omit [Nonempty B] in
private lemma one_split_or_local :
    IsR3SplitOrLocal (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) ∅ := by
  constructor
  · intro u _
    refine ⟨u, 1, by simp, by simp, fun b m a => ?_⟩
    by_cases hm : m = u <;> simp [Matrix.one_apply, hm]
  · simp

private lemma swap_readout_zero (ctx : QuantumContext B)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (X : CMatrix (Qubit × B) (Qubit × B))
    (h : partialTraceRight (swapWholeMatrix W * (ctx.swap.ω.matrix ⊗ₖ X) *
      (swapWholeMatrix W)ᴴ) = 0) :
    partialTraceRight (W * (ctx.ω.matrix ⊗ₖ X) * Wᴴ) = 0 := by
  rw [swap_matter_readout] at h
  have hs := congrArg swapPathMatrix h
  rw [swapPathMatrix_involutive] at hs
  exact hs

private lemma swap_ppt (X : CMatrix Path Path)
    (h : (Classification.partialTranspose (swapPathMatrix X)).PosSemidef) :
    (Classification.partialTranspose X).PosSemidef := by
  have he : Classification.partialTranspose X =
      (swapPathMatrix (Classification.partialTranspose (swapPathMatrix X)))ᵀ := rfl
  rw [he]
  exact (h.submatrix (Equiv.prodComm Qubit Qubit)).transpose

/-- The generalized column tables alone give the degree-one bound for the
current word. The strict shadow representation then gives the diagonal sum. -/
theorem r3_3B3_wordGen_offdiag_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hW : Is3B3WordGen ctx w) :
    (∀ u v : Qubit × B, u ≠ v →
      partialTraceRight (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * (localCircuit w)ᴴ) = 0) ∧
    (∀ ρ : CMatrix (Qubit × B) (Qubit × B),
      partialTraceRight (localCircuit w * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit w)ᴴ) =
        ∑ u, ρ u u • partialTraceRight
          (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * (localCircuit w)ᴴ)) := by
  let w' := w.map LocalLetter.swap
  have hLeg' := is3B3LegalWord_swap ctx w hLeg
  have hKern' (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hOneA (c : QuantumContext B) : localLiftA 1 ∈ c.G := by
    rw [localLiftA_one]
    exact c.hG_one
  have hOneB (c : QuantumContext B) : localLiftB 1 ∈ c.G := by
    rw [localLiftB_one]
    exact c.hG_one
  have hDegree (u : Qubit × B) : ∃ partner : Qubit × B, ∀ v, v ≠ u → v ≠ partner →
      partialTraceRight (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) *
        (localCircuit w)ᴴ) = 0 := by
    rcases hW u with h | h | h | h | h
    · refine ⟨u, fun v hv _ => ?_⟩
      simpa only [localLiftA_one, Matrix.one_mul] using
        r3_3B3_gw_offdiag_fwd2_T1 ctx H hH hDiag hNe hKern w hLeg.1 1 (hOneA ctx) ∅
          one_split_or_local u v hv.symm h
    · simpa only [localLiftA_one, Matrix.one_mul] using
        r3_3B3_gw_offdiag_fwd2_T2A_of_common_output ctx H hH hDiag hNe hKern w hLeg.1
          1 (hOneA ctx) ∅ one_split_or_local u h 0 (fun _ hm => (Set.notMem_empty _ hm).elim)
    · obtain ⟨p, hp⟩ := r3_3B3_gw_offdiag_fwd2_T2A_of_common_output ctx.swap H hH hDiag hNe hKern'
        w' hLeg'.1 1 (hOneA ctx.swap) ∅ one_split_or_local u h 0 (fun _ hm => (Set.notMem_empty _ hm).elim)
      refine ⟨p, fun v hv hpv => swap_readout_zero ctx _ _ ?_⟩
      simpa only [localLiftA_one, Matrix.one_mul, w', ← localCircuit_swap w] using hp v hv hpv
    · simpa only [localLiftB_one, Matrix.one_mul] using
        r3_3B3_gw_offdiag_fwd2_T4AGen_localB ctx H hH hDiag hNe hKern w hLeg.1
          1 (hOneB ctx) ∅ one_split_or_local u h (fun _ hm => (Set.notMem_empty _ hm).elim)
    · obtain ⟨p, hp⟩ := r3_3B3_gw_offdiag_fwd2_T4AGen_localB ctx.swap H hH hDiag hNe hKern'
        w' hLeg'.1 1 (hOneB ctx.swap) ∅ one_split_or_local u h (fun _ hm => (Set.notMem_empty _ hm).elim)
      refine ⟨p, fun v hv hpv => swap_readout_zero ctx _ _ ?_⟩
      simpa only [localLiftB_one, Matrix.one_mul, w', ← localCircuit_swap w] using hp v hv hpv
  apply r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3
    (localCircuit w) (localCircuit_mem_G_of_3B3 ctx w hLeg.1)
  intro C _ hC hOff u
  obtain ⟨p, hp⟩ := hDegree u
  refine ⟨p, fun v hv hpv => ?_⟩
  have hz := hp v hv hpv
  rw [hOff u v hv.symm] at hz
  exact (smul_eq_zero.mp hz).resolve_right hC

private lemma typeTwoA_siteB_basis_ppt (ctx : QuantumContext B) (w : List (LocalLetter B))
    (u : Qubit × B) (h : Is3B3T2A ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) :
    let V := localLiftB g * localCircuit w
    (Classification.partialTranspose (partialTraceRight
      (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  obtain ⟨m₀, m₁, _, UA, _, L₀, L₁, hm, _, _, _, _, _, _, _, _, _, _, hU, _, _, _, _⟩ := h
  let F (k : Qubit × B) : Matrix Qubit Path ℂ := if k = m₀ then L₀ else if k = m₁ then L₁ else 0
  have hFixed (a b : Qubit) (k : Qubit × B) (p : Path) :
      localCircuit w ((a,b),k) (p,u) = UA a 0 * F k b p := by
    rcases p with ⟨x,y⟩
    rw [hU]
    by_cases h₀ : k = m₀ <;> by_cases h₁ : k = m₁ <;> simp [F, h₀, h₁, hm.symm]
  exact r3_3B3_siteB_basis_ppt_of_fixed_A ctx.ω.matrix ctx.ω.positive g (localCircuit w)
      u (fun a => UA a 0) F hFixed

private lemma word_basis_ppt (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hW : Is3B3WordGen ctx w) (u : Qubit × B) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * (localCircuit w)ᴴ))).PosSemidef := by
  rcases hW u with h | h | h | h | h
  · obtain ⟨m, U, _, _, hPPT, hCol⟩ := h
    rw [single_input_block_sum, Finset.sum_eq_single m]
    · have hBlock : (Matrix.of fun p q : Path => localCircuit w (p,m) (q,u)) = U := by
        ext p q
        simp [hCol]
      rw [hBlock]
      exact hPPT
    · intro k _ hk
      have hBlock : (Matrix.of fun p q : Path => localCircuit w (p,k) (q,u)) = 0 := by
        ext p q
        simp [hCol, hk]
      simp [hBlock]
    · simp
  · simpa only [localLiftB_one, Matrix.one_mul] using typeTwoA_siteB_basis_ppt ctx w u h 1
  · apply swap_ppt
    rw [← swap_matter_readout, localCircuit_swap]
    simpa only [localLiftB_one, Matrix.one_mul] using typeTwoA_siteB_basis_ppt ctx.swap _ u h 1
  · simpa only [localLiftA_one, Matrix.one_mul] using r3_3B3_T4AGen_siteA_basis_ppt ctx w u h 1
  · apply swap_ppt
    rw [← swap_matter_readout, localCircuit_swap]
    simpa only [localLiftA_one, Matrix.one_mul] using r3_3B3_T4AGen_siteA_basis_ppt ctx.swap _ u h 1

/-- Generalized Type 4 words have PPT readouts on all positive mediator
inputs, with no restriction on the dimensions of the other graph components. -/
theorem r3_3B3_wordGen_ppt (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w) (hW : Is3B3WordGen ctx w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit w * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit w)ᴴ))).PosSemidef := by
  let f (u : Qubit × B) := partialTraceRight
    (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * (localCircuit w)ᴴ)
  rw [(r3_3B3_wordGen_offdiag_zero ctx H hH hDiag hNe hKern c₀ hGe3 w hLeg hW).2 ρ]
  change (Classification.partialTranspose (∑ u, ρ u u • f u)).PosSemidef
  exact ppt_of_weighted_basis_outputs ρ hρ f (word_basis_ppt ctx w hW)

/-- All five column alternatives give the forward pinching identity when
the exterior split crossings for each column have a common output qubit. -/
theorem r3_3B3_siteA_offdiag_zero_of_boundary_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hW : Is3B3WordGen ctx w)
    (hCommon : ∀ u, ∃ c : Qubit, ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c) :
    let V := localLiftA g * localCircuit w
    (∀ u v : Qubit × B, u ≠ v →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0) ∧
    (∀ ρ : CMatrix (Qubit × B) (Qubit × B),
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ) =
        ∑ u, ρ u u • partialTraceRight
          (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ)) := by
  dsimp only
  let V := localLiftA g * localCircuit w
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hLeg.1)
  let w' := w.map LocalLetter.swap
  have hLeg' := is3B3LegalWord_swap ctx w hLeg
  have hg' : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  have hKern' (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  apply r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3 V hVG
  intro C _ hC hOff u
  obtain ⟨c, hc⟩ := hCommon u
  have hKill (v : Qubit × B) (hv : v ≠ u)
      (hZero : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v (1 : ℂ)) * Vᴴ) = 0) :
      H v u = 0 := by
    rw [hOff u v hv.symm] at hZero
    exact (smul_eq_zero.mp hZero).resolve_right hC
  rcases hW u with h | h | h | h | h
  · exact ⟨u, fun v hv _ => hKill v hv
      (r3_3B3_gw_offdiag_fwd2_T1 ctx H hH hDiag hNe hKern w hLeg.1 g hg S hSplit u v hv.symm h)⟩
  · obtain ⟨p, hp⟩ := r3_3B3_gw_offdiag_fwd2_T2A_of_boundary_output ctx H hH hDiag hNe hKern
      w hLeg.1 g hg S hSplit u h c hc
    exact ⟨p, fun v hv hvp => hKill v hv (hp v hv hvp)⟩
  · exact ⟨u, fun v hv _ => hKill v hv
      (r3_3B3_gw_offdiag_fwd2_T2B_of_boundary_output ctx H hH hDiag hNe hKern
        w hLeg.1 g hg S hSplit u h c hc v hv)⟩
  · exact r3_3B3_gw_offdiag_fwd2_T4AGen_siteA_of_boundary_output ctx H hH hDiag hNe hKern
      w hLeg.1 g hg S hSplit u h c hc C hC (hOff u)
  · have hc' (m : Qubit × B) (hm : m ∈ S)
        (hReach : ∃ a b p, localCircuit w' ((a,b),m) (p,u) ≠ 0)
        (j : Qubit × B) (hOutside : ∀ a b p, localCircuit w' ((a,b),j) (p,u) = 0)
        (hLink : ∃ b k x y, g (b,k) (x,m) ≠ 0 ∧ g (1-b,k) (y,j) ≠ 0)
        (b : Qubit) (k : Qubit × B) (x : Qubit) (he : g (b,k) (x,m) ≠ 0) : b = c := by
      obtain ⟨a', b', ⟨d,e⟩, hEntry⟩ := hReach
      exact hc m hm ⟨b',a',(e,d),by simpa only [w', ← localCircuit_swap w] using hEntry⟩
        j (fun a b ⟨d,e⟩ => by simpa only [w', ← localCircuit_swap w] using hOutside b a (e,d))
        hLink b k x he
    obtain ⟨p, hp⟩ := r3_3B3_gw_offdiag_fwd2_T4AGen_siteB_of_boundary_output ctx.swap
      H hH hDiag hNe hKern' w' hLeg'.1 g hg' S hSplit u h c hc'
    refine ⟨p, fun v hv hvp => hKill v hv (swap_readout_zero ctx V _ ?_)⟩
    have hz := hp v hv hvp
    rw [show localCircuit w' = swapWholeMatrix (localCircuit w) from (localCircuit_swap w).symm,
      ← localLiftA_swap, ← swapWholeMatrix_mul] at hz
    exact hz

omit [Nonempty B] in
private lemma siteA_output_block
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S) (u k : Qubit × B) :
    let V := localLiftA g * W
    (∃ (m : Qubit × B) (U : CMatrix Qubit Qubit),
      ∀ a b p, V ((a,b),k) (p,u) = ∑ x : Qubit, U a x * W ((x,b),m) (p,u)) ∨
    ∃ (m : Qubit → Qubit × B) (c : Qubit) (φ : Qubit → ℂ),
      m 0 ≠ m 1 ∧ (∀ a, φ a * star (φ a) = 1) ∧
      ∀ a b p, V ((a,b),k) (p,u) = φ a * W ((c,b),m a) (p,u) := by
  dsimp only
  obtain ⟨T, hT⟩ := isR3SplitOrLocal_conjTranspose g S hSplit hgr
  have hSum (a b : Qubit) (p : Path) :
      (localLiftA g * W) ((a,b),k) (p,u) =
        ∑ x : Qubit, ∑ m : Qubit × B, g (a,k) (x,m) * W ((x,b),m) (p,u) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit × B),
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp
  by_cases hk : k ∈ T
  · obtain ⟨_, c, m₀, m₁, φ₀, φ₁, _, _, _, _, hm, hφ₀, hφ₁, _, _, _, h₀, h₁, _, _⟩ := hT.2 k hk
    let m (a : Qubit) := if a = 0 then m₀ else m₁
    let φ (a : Qubit) := star (if a = 0 then φ₀ else φ₁)
    have hForm (a x : Qubit) (j : Qubit × B) : g (a,k) (x,j) = if x = c ∧ j = m a then φ a else 0 := by
      have hh : gᴴ (x,j) (a,k) = if x = c ∧ j = m a then star (φ a) else 0 := by
        fin_cases a
        · simpa [m, φ] using h₀ x j
        · simpa [m, φ] using h₁ x j
      simpa [Matrix.conjTranspose_apply, apply_ite star] using congrArg star hh
    have hφ (a : Qubit) : φ a * star (φ a) = 1 := by
      fin_cases a
      · change star φ₀ * star (star φ₀) = 1
        rw [star_star, mul_comm, hφ₀]
      · change star φ₁ * star (star φ₁) = 1
        rw [star_star, mul_comm, hφ₁]
    refine Or.inr ⟨m, c, φ, hm, hφ, ?_⟩
    intro a b p
    rw [hSum, Finset.sum_eq_single c]
    · simp [hForm]
    · intro x _ hx
      simp [hForm, hx]
    · simp
  · left
    obtain ⟨m, U, _, _, hU⟩ := hT.1 k hk
    refine ⟨m, Uᴴ, fun a b p => ?_⟩
    rw [hSum]
    have hForm (x : Qubit) (j : Qubit × B) : g (a,k) (x,j) = if j = m then Uᴴ a x else 0 := by
      simpa [Matrix.conjTranspose_apply, apply_ite star] using congrArg star (hU x j a)
    simp [hForm]

set_option maxHeartbeats 800000 in
private lemma typeTwoA_siteA_basis_ppt (ctx : QuantumContext B) (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (h : Is3B3T2A ctx w u) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftA g * localCircuit w
  obtain ⟨m₀, m₁, _, U, _, L₀, L₁, hm, _, _, _, _, _, _, _, _, _, hEq, hW, _, _, _, _⟩ := h
  let F (m : Qubit × B) : Matrix Qubit Path ℂ := if m = m₀ then L₀ else if m = m₁ then L₁ else 0
  have hF (a b : Qubit) (m : Qubit × B) (p : Path) :
      localCircuit w ((a,b),m) (p,u) = U a 0 * F m b p := by
    rcases p with ⟨x,y⟩
    rw [hW]
    by_cases h₀ : m = m₀ <;> by_cases h₁ : m = m₁ <;> simp [F, h₀, h₁, hm.symm]
  rw [single_input_block_sum]
  have hPT (f : (Qubit × B) → CMatrix Path Path) :
      Classification.partialTranspose (∑ k, f k) = ∑ k, Classification.partialTranspose (f k) := by
    ext ⟨a,b⟩ ⟨a',b'⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  apply Matrix.posSemidef_sum
  intro k _
  let K : CMatrix Path Path := Matrix.of fun p r => V (p,k) (r,u)
  change (Classification.partialTranspose (K * ctx.ω.matrix * Kᴴ)).PosSemidef
  rcases siteA_output_block (localCircuit w) g hgr S hSplit u k with
    ⟨m, U', he⟩ | ⟨m, c, φ, hm', hφ, he⟩
  · have hK : K = fun p r => (∑ x : Qubit, U' p.1 x * U x 0) * F m p.2 r := by
      ext ⟨a,b⟩ r
      change V ((a,b),k) (r,u) = (∑ x : Qubit, U' a x * U x 0) * F m b r
      calc
        _ = ∑ x : Qubit, U' a x * localCircuit w ((x,b),m) (r,u) := he a b r
        _ = _ := by
          simp only [hF, Finset.sum_mul]
          exact Finset.sum_congr rfl fun x _ => by ring
    rw [hK]
    exact r3_3B3_rank1A_gen_ppt ctx.ω.matrix ctx.ω.positive (fun a => ∑ x : Qubit, U' a x * U x 0) (F m)
  · have hK (a b : Qubit) (p : Path) : K (a,b) p = φ a * U c 0 * F (m a) b p := by
      simpa only [hF, mul_assoc] using he a b p
    by_cases hIn : ∀ a, m a = m₀ ∨ m a = m₁
    · have hDiag (a b b' : Qubit) :
          (K * ctx.ω.matrix * Kᴴ) (a,b) (a,b') =
            (U c 0 * star (U c 0)) * (L₀ * ctx.ω.matrix * L₀ᴴ) b b' := by
        have hS : F (m a) * ctx.ω.matrix * (F (m a))ᴴ = L₀ * ctx.ω.matrix * L₀ᴴ := by
          rcases hIn a with h | h
          · simp [F, h]
          · simpa [F, h, hm.symm] using hEq.symm
        rw [← hS]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hK, star_mul',
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        linear_combination
          (U c 0 * star (U c 0) * F (m a) b j * ctx.ω.matrix j i * star (F (m a) b' i)) * hφ a
      exact r3_3B3_aeq_ppt _ (ctx.ω.positive.mul_mul_conjTranspose_same K)
        (fun b b' => (hDiag 0 b b').trans (hDiag 1 b b').symm)
    · push_neg at hIn
      obtain ⟨d, hd₀, hd₁⟩ := hIn
      have hZ (b : Qubit) (r : Path) : K (d,b) r = 0 := by simp [hK, F, hd₀, hd₁]
      let x (a : Qubit) : ℂ := if a = d then 0 else φ a * U c 0
      have hForm : K = fun p r => x p.1 * F (m (1-d)) p.2 r := by
        ext ⟨a,b⟩ r
        have ha : a = d ∨ a = 1 - d := by fin_cases a <;> fin_cases d <;> decide
        rcases ha with rfl | rfl
        · simp [x, hZ]
        · have hn : 1 - d ≠ d := by fin_cases d <;> decide
          simp [x, hn, hK]
      rw [hForm]
      exact r3_3B3_rank1A_gen_ppt ctx.ω.matrix ctx.ω.positive x (F (m (1-d)))

set_option maxHeartbeats 800000 in
private lemma typeOne_siteA_basis_ppt (ctx : QuantumContext B) (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u : Qubit × B) (h : Is3B3T1 ctx w u) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftA g * localCircuit w
  obtain ⟨m, U, _, _, hU, hW⟩ := h
  rw [single_input_block_sum]
  have hPT (f : (Qubit × B) → CMatrix Path Path) :
      Classification.partialTranspose (∑ k, f k) = ∑ k, Classification.partialTranspose (f k) := by
    ext ⟨a,b⟩ ⟨a',b'⟩
    simp [Classification.partialTranspose, Matrix.sum_apply]
  rw [hPT]
  apply Matrix.posSemidef_sum
  intro k _
  let K : CMatrix Path Path := Matrix.of fun p r => V (p,k) (r,u)
  change (Classification.partialTranspose (K * ctx.ω.matrix * Kᴴ)).PosSemidef
  rcases siteA_output_block (localCircuit w) g hgr S hSplit u k with
    ⟨j, U', he⟩ | ⟨j, c, φ, hj, _, he⟩
  · by_cases hj : j = m
    · let F : CMatrix Path Path := U' ⊗ₖ (1 : CMatrix Qubit Qubit)
      have hK : K = F * U := by
        ext ⟨a,b⟩ r
        rw [show K (a,b) r = _ from he a b r]
        simp [Matrix.mul_apply, F, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
          Matrix.one_apply, hW, hj]
      rw [hK]
      simpa only [F, Matrix.conjTranspose_mul, Matrix.mul_assoc] using
        partialTranspose_conj_local_posSemidef U' 1 _ hU
    · have hK : K = 0 := by
        ext ⟨a,b⟩ r
        rw [show K (a,b) r = _ from he a b r]
        simp [hW, hj]
      have h0 : Classification.partialTranspose (0 : CMatrix Path Path) = 0 := rfl
      rw [hK, Matrix.zero_mul, Matrix.zero_mul, h0]
      exact Matrix.PosSemidef.zero
  · let x (a : Qubit) : ℂ := if j a = m then φ a else 0
    have hK : K = fun p r => x p.1 * U (c,p.2) r := by
      ext ⟨a,b⟩ r
      rw [show K (a,b) r = _ from he a b r, hW]
      by_cases ha : j a = m <;> simp [x, ha]
    rw [hK]
    exact r3_3B3_rank1A_gen_ppt ctx.ω.matrix ctx.ω.positive x (fun b r => U (c,b) r)

/-- Every basis input remains PPT after a site-A append to any of the
generalized column alternatives. -/
theorem r3_3B3_siteA_basis_ppt_of_wordGen (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hW : Is3B3WordGen ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S) (u : Qubit × B) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ))).PosSemidef := by
  dsimp only
  rcases hW u with h | h | h | h | h
  · exact typeOne_siteA_basis_ppt ctx w g hgr S hSplit u h
  · exact typeTwoA_siteA_basis_ppt ctx w g hgr S hSplit u h
  · apply swap_ppt
    rw [← swap_matter_readout, swapWholeMatrix_mul, localLiftA_swap, localCircuit_swap]
    exact typeTwoA_siteB_basis_ppt ctx.swap _ u h g
  · exact r3_3B3_T4AGen_siteA_basis_ppt ctx w u h g
  · apply swap_ppt
    rw [← swap_matter_readout, swapWholeMatrix_mul, localLiftA_swap, localCircuit_swap]
    exact r3_3B3_T4AGen_siteB_basis_ppt ctx.swap _ u h g

/-- A local B append preserves an entire word of generalized Type 4A
columns. The degree bound proves its cross equations before refactorization. -/
theorem r3_3B3_step_siteB_T4AGen_local_all (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hT4 : ∀ u, Is3B3T4AGen ctx w u)
    (hLocal : ∀ u k, k ∈ S → ∀ a b p, localCircuit w ((a,b),k) (p,u) = 0) :
    ∀ u, Is3B3T4AGen ctx (w ++ [.siteB g]) u := by
  let V := localLiftB g * localCircuit w
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hZero := (r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3 V hVG
    (fun C _ hC hOff u => by
      obtain ⟨p, hp⟩ := r3_3B3_gw_offdiag_fwd2_T4AGen_localB ctx H hH hDiag hNe hKern w hMem
        g hg S hSplit u (hT4 u) (hLocal u)
      refine ⟨p, fun v hv hvp => ?_⟩
      have hz := hp v hv hvp
      rw [hOff u v hv.symm] at hz
      exact (smul_eq_zero.mp hz).resolve_right hC)).1
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]
  have hGl := localLiftA_unitary_left g (ctx.swap.hG_unit _ hg').1
  intro u
  exact r3_3B3_step_siteB_T4AGen_local ctx w u (hT4 u) g (mul_eq_one_comm.mp hGl)
    S hSplit (hLocal u) hZero

/-- A site-A update of any generalized word is PPT for every positive
mediator input when each column's exterior split crossings use one output
qubit. Its diagonal basis responses require no common-output restriction. -/
theorem r3_3B3_siteA_ppt_of_boundary_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hW : Is3B3WordGen ctx w)
    (hCommon : ∀ u, ∃ c : Qubit, ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftA g * localCircuit w
  have hPinch := (r3_3B3_siteA_offdiag_zero_of_boundary_output ctx H hH hDiag hNe hKern
    c₀ hGe3 w hLeg g hg S hSplit hW hCommon).2
  let f (u : Qubit × B) := partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ)
  rw [hPinch ρ]
  change (Classification.partialTranspose (∑ u, ρ u u • f u)).PosSemidef
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  exact ppt_of_weighted_basis_outputs ρ hρ f (r3_3B3_siteA_basis_ppt_of_wordGen ctx w hW g hgr S hSplit)

/-- The site-B version of the generalized word update follows by exchanging
the two matter sites in both the word and the strict shadow kernel. -/
theorem r3_3B3_siteB_ppt_of_boundary_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hLeg : Is3B3LegalWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hW : Is3B3WordGen ctx w)
    (hCommon : ∀ u, ∃ c : Qubit, ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let V := localLiftB g * localCircuit w
    (Classification.partialTranspose (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  dsimp only
  let w' := w.map LocalLetter.swap
  have hg' : localLiftA g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA g) ∈ ctx.G
    rwa [localLiftA_swap]
  have hCommon' (u : Qubit × B) : ∃ c : Qubit, ∀ m ∈ S,
      (∃ a b p, localCircuit w' ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w' ((a,b),j) (p,u) = 0) →
      (∃ b k x y, g (b,k) (x,m) ≠ 0 ∧ g (1-b,k) (y,j) ≠ 0) →
      ∀ b k x, g (b,k) (x,m) ≠ 0 → b = c := by
    obtain ⟨c, hc⟩ := hCommon u
    refine ⟨c, ?_⟩
    intro m hm hReach j hOutside hLink b k x he
    obtain ⟨a', b', ⟨d,e⟩, hEntry⟩ := hReach
    exact hc m hm ⟨b',a',(e,d),by simpa only [w', ← localCircuit_swap w] using hEntry⟩
      j (fun a b ⟨d,e⟩ => by simpa only [w', ← localCircuit_swap w] using hOutside b a (e,d))
      hLink b k x he
  apply swap_ppt
  rw [← swap_matter_readout, swapWholeMatrix_mul, localLiftB_swap, localCircuit_swap]
  exact r3_3B3_siteA_ppt_of_boundary_output ctx.swap H hH hDiag hNe
    (fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)) c₀ hGe3 w'
    (is3B3LegalWord_swap ctx w hLeg) g hg' S hSplit (is3B3WordGen_swap ctx w hW) hCommon' ρ hρ

/-- The site-A split update is PPT for all positive mediator inputs when
every initial column has a generalized Type 4A table and each column's
crossings to outside its table use one output color. The color may depend
on the initial column. -/
theorem r3_3B3_T4AGen_siteA_ppt_of_boundary_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hT4 : ∀ u, Is3B3T4AGen ctx w u)
    (hCommon : ∀ u, ∃ c : Qubit, ∀ m ∈ S,
      (∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) →
      ∀ j, (∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) →
      (∃ a k x y, g (a,k) (x,m) ≠ 0 ∧ g (1-a,k) (y,j) ≠ 0) →
      ∀ a k x, g (a,k) (x,m) ≠ 0 → a = c)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftA g * localCircuit w
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hPinch := (r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3 V hVG
    (fun C _ hC hOff u => by
      obtain ⟨c, hc⟩ := hCommon u
      exact r3_3B3_gw_offdiag_fwd2_T4AGen_siteA_of_boundary_output ctx H hH hDiag hNe hKern
        w hMem g hg S hSplit u (hT4 u) c hc C hC (hOff u))).2
  let f (u : Qubit × B) := partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u u (1 : ℂ)) * Vᴴ)
  rw [hPinch ρ]
  change (Classification.partialTranspose (∑ u, ρ u u • f u)).PosSemidef
  exact ppt_of_weighted_basis_outputs ρ hρ f
    (fun u => r3_3B3_T4AGen_siteA_basis_ppt ctx w u (hT4 u) g)

end WordReadout

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close
