import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

open FrozenCarrier Semantics ConcreteSemantics Mediation Process
open HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R12ClockedGraphs
open HeadlineShadowGQuantumB2Ge3FinalClose

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem mul_support_partition {M I : Type*} [Fintype M]
    (part : M → I) (σ τ : Equiv.Perm I)
    (U V : CMatrix (Whole M) (Whole M))
    (hU : ∀ p q i j, part i ≠ σ (part j) → U (p,i) (q,j) = 0)
    (hV : ∀ p q i j, part i ≠ τ (part j) → V (p,i) (q,j) = 0) :
    ∀ p q i j, part i ≠ σ (τ (part j)) → (U * V) (p,i) (q,j) = 0 := by
  intro p q i j hij
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ⟨r,k⟩ _ => ?_
  by_cases hk : part k = τ (part j)
  · rw [hU p r i k (by simpa only [hk] using hij), zero_mul]
  · rw [hV r q k j hk, mul_zero]

omit [Nonempty B] in
private theorem circuit_support_partition {I : Type*}
    (part : Qubit × B → I) (word : List (LocalLetter B))
    (hLetter : ∀ l ∈ word, ∃ σ : Equiv.Perm I,
      ∀ p q i j, part i ≠ σ (part j) → l.toMatrix (p,i) (q,j) = 0) :
    ∃ σ : Equiv.Perm I, ∀ p q i j, part i ≠ σ (part j) →
      localCircuit word (p,i) (q,j) = 0 := by
  induction word with
  | nil =>
    refine ⟨Equiv.refl I, fun p q i j hij => ?_⟩
    exact Matrix.one_apply_ne (fun h => hij (congrArg (part ∘ Prod.snd) h))
  | cons l word ih =>
    obtain ⟨σ, hσ⟩ := hLetter l List.mem_cons_self
    obtain ⟨τ, hτ⟩ := ih fun k hk => hLetter k (List.mem_cons_of_mem l hk)
    exact ⟨σ.trans τ, mul_support_partition part τ σ _ _ hτ hσ⟩

private theorem compressedEffect_eq_row_gram {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (k i j : M) :
    compressedEffect ω W k i j =
      ∑ p : Path, ∑ q : Path, ω p q *
        ∑ r : Path, star (W (r,k) (q,i)) * W (r,k) (p,j) := by
  unfold compressedEffect
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  congr 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single k]
  · congr 1
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single r]
    · rw [Finset.sum_eq_single k]
      · simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
      · intro m _ hm
        simp [Matrix.kroneckerMap_apply, Ne.symm hm]
      · simp
    · intro s _ hs
      simp [Matrix.kroneckerMap_apply, hs]
    · simp
  · intro m _ hm
    have hz : (Wᴴ * ((1 : CMatrix Path Path) ⊗ₖ Matrix.single k k (1 : ℂ))) (q,i) (r,m) = 0 := by
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro ⟨s,n⟩ _
      simp [Matrix.kroneckerMap_apply, Ne.symm hm]
    rw [hz, zero_mul]
  · simp

private theorem population_zero_across_partition {I : Type*}
    (ctx : QuantumContext B) (part : Qubit × B → I)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (σ : Equiv.Perm I)
    (hW : ∀ p q i j, part i ≠ σ (part j) → W (p,i) (q,j) = 0)
    (k i j : Qubit × B) (hij : part i ≠ part j) :
    compressedEffect ctx.ω.matrix W k i j = 0 := by
  rw [compressedEffect_eq_row_gram]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
  suffices hz : ∑ r : Path, star (W (r,k) (q,i)) * W (r,k) (p,j) = 0 by
    rw [hz, mul_zero]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hi : part k = σ (part i)
  · have hj : part k ≠ σ (part j) := fun h => hij (σ.injective (hi.symm.trans h))
    rw [hW r p k j hj, mul_zero]
  · rw [hW r q k i hi, star_zero, zero_mul]

/-- A common coordinate partition permuted by each terminal letter must
contain both ends of every shadow edge in the same part. The terminal
realization is supplied by `quantum_model_to_context` on the native model. -/
theorem ctx_strictB2_terminal_partition_contains_edges {I : Type*}
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (terminal : List (LocalLetter B)) (hT : localCircuit terminal = ctx.T)
    (part : Qubit × B → I)
    (hLetter : ∀ l ∈ terminal, ∃ σ : Equiv.Perm I,
      ∀ p q i j, part i ≠ σ (part j) → l.toMatrix (p,i) (q,j) = 0)
    (a b : Qubit × B) (hab : H a b ≠ 0) :
    part a = part b := by
  obtain ⟨σ, hσ⟩ := circuit_support_partition part terminal hLetter
  obtain ⟨k, hk⟩ := ctx_strictB2_defining_population_hits_all_edges ctx H hH hDiag hKern a b hab
  by_contra hne
  rw [← hT] at hk
  exact hk a b hab (population_zero_across_partition ctx part _ σ hσ k a b hne)

/-- For a connected strict shadow, a partition respected by the terminal
letters has a single nonempty part. -/
theorem ctx_strictB2_connected_terminal_partition_constant {I : Type*}
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (terminal : List (LocalLetter B)) (hT : localCircuit terminal = ctx.T)
    (part : Qubit × B → I)
    (hLetter : ∀ l ∈ terminal, ∃ σ : Equiv.Perm I,
      ∀ p q i j, part i ≠ σ (part j) → l.toMatrix (p,i) (q,j) = 0)
    (i j : Qubit × B) :
    part i = part j := by
  induction hConn i j with
  | refl => rfl
  | tail _ hEdge ih =>
    exact ih.trans
      (ctx_strictB2_terminal_partition_contains_edges ctx H hH hDiag hKern terminal hT part
        hLetter _ _ hEdge.2)

open HeadlineShadowGQuantumB2FourVertexClose
  (IsMediatorDiag IsProductLocalA)
open HeadlineShadowGQuantumB2Ge3Master
  (HasOneSitePassiveSepClosureA oneSitePassiveSepClosureA_sep)
open HeadlineShadowGQuantumB2Ge3ZeroWrapper (twoSite_active_conj_blocks_in_L)
open HeadlineShadowGQuantumB2ShiftedAndR2Close (gBlk_conjTranspose)
open private swap_strict_kernel from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish
open private gBlk_mul_zw from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

private theorem constant_column_of_distance_two
    {M : Type*} (H : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (a b c : M) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    {X : Type*} (u : M → X)
    (hTwo : ∀ i j k, H i j ≠ 0 → H i k ≠ 0 → u j = u k) :
    ∀ i j, u i = u j := by
  have hSym (i j : M) (hij : H i j ≠ 0) : H j i ≠ 0 := by
    have hh := congrFun (congrFun hH.eq i) j
    intro hz
    apply hij
    simpa [Matrix.conjTranspose_apply, hz] using hh.symm
  have hab' : u a = u b := hTwo c a b hca (hSym b c hbc)
  have hReach (i : M) (h : graphReach H a i) :
      u i = u a ∧ ∀ j, H i j ≠ 0 → u j = u a := by
    induction h with
    | refl =>
      exact ⟨rfl, fun j hj => (hTwo a j b hj hab).trans hab'.symm⟩
    | @tail i k _ hk ih =>
      exact ⟨ih.2 k hk.2, fun j hj => (hTwo k j i hj (hSym i k hk.2)).trans ih.1⟩
  intro i j
  exact (hReach i (hConn a i)).1.trans (hReach j (hConn a j)).1.symm

private theorem mediatorDiag_gBlk {M : Type*} [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ r s i j, g (r,i) (s,j) = if i = j then U j r s else 0) (r s : Qubit) :
    gBlk g r s = Matrix.diagonal (fun i => U i r s) := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [gBlk, hU]
  · simp [gBlk, hU, hij]

private theorem mediatorDiag_block_mul {M : Type*} [Fintype M] [DecidableEq M]
    (g h : CMatrix (Qubit × M) (Qubit × M)) (U V : M → CMatrix Qubit Qubit)
    (hU : ∀ r s, gBlk g r s = Matrix.diagonal (fun i => U i r s))
    (hV : ∀ r s, gBlk h r s = Matrix.diagonal (fun i => V i r s))
    (i : M) (r s : Qubit) :
    gBlk (g * h) r s i i = (U i * V i) r s := by
  rw [gBlk_mul_zw, hU, hU, hV, hV]
  simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem ctx_mediatorDiag_const_column_closure
    (ctx : QuantumContext B) (q : Qubit)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (hCol : ∀ g, localLiftA g ∈ ctx.G → ∀ r i j, gBlk g r q i i = gBlk g r q j j) :
    HasOneSitePassiveSepClosureA ctx := by
  let q' := Equiv.swap 0 1 q
  have hq : q' ≠ q := by fin_cases q <;> decide
  have hCases (s : Qubit) : s = q ∨ s = q' := by
    fin_cases q <;> fin_cases s <;> decide
  by_cases hMix : ∃ h, localLiftA h ∈ ctx.G ∧ ∃ i, gBlk h q' q i i ≠ 0
  · obtain ⟨h, hh, k, hk⟩ := hMix
    obtain ⟨V, hV⟩ := hDiagA h hh
    have hVB := mediatorDiag_gBlk h V hV
    have hSame (i j : Qubit × B) (r : Qubit) : V i r q = V j r q := by
      simpa only [hVB, Matrix.diagonal_apply_eq] using hCol h hh r i j
    have hVne : V k q' q ≠ 0 := by simpa only [hVB, Matrix.diagonal_apply_eq] using hk
    right
    left
    intro g hg
    obtain ⟨U, hU⟩ := hDiagA g hg
    have hUB := mediatorDiag_gBlk g U hU
    have hProd : localLiftA (g * h) ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
      exact ctx.hG_mul _ hg _ hh
    have hConst (i : Qubit × B) (r s : Qubit) : U i r s = U k r s := by
      have hc := hCol g hg r i k
      simp only [hUB, Matrix.diagonal_apply_eq] at hc
      rcases hCases s with rfl | rfl
      · exact hc
      · have he := hCol (g * h) hProd r i k
        rw [mediatorDiag_block_mul g h U V hUB hVB, mediatorDiag_block_mul g h U V hUB hVB] at he
        have hSum (f : Qubit → ℂ) : ∑ s, f s = f q + f q' := by
          fin_cases q <;> simp [q', Fin.sum_univ_two, add_comm]
        simp only [Matrix.mul_apply, hSum, hSame i k, hc] at he
        exact mul_right_cancel₀ hVne (add_left_cancel he)
    refine ⟨U k, 1, ?_⟩
    ext ⟨r,i⟩ ⟨s,j⟩
    by_cases hij : i = j
    · subst j
      simp [hU, hConst, Matrix.kroneckerMap_apply]
    · simp [hU, hij, Matrix.kroneckerMap_apply]
  · push_neg at hMix
    left
    intro g hg
    obtain ⟨U, hU⟩ := hDiagA g hg
    have hAdj : localLiftA gᴴ ∈ ctx.G := by
      rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
      exact ctx.hG_adj _ hg
    refine ⟨Equiv.refl Qubit, fun r s i j hrs => ?_⟩
    by_cases hij : i = j
    · subst j
      change r ≠ s at hrs
      rcases hCases s with rfl | rfl
      · have hr : r = q' := (hCases r).resolve_left hrs
        subst r
        exact hMix g hg i
      · have hr : r = q := (hCases r).resolve_right hrs
        subst r
        have hz := hMix gᴴ hAdj i
        rw [gBlk_conjTranspose, Matrix.conjTranspose_apply] at hz
        exact star_eq_zero.mp hz
    · simp [hU, hij]

private theorem mediatorDiag_fibre_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (U : M → CMatrix Qubit Qubit)
    (hU : ∀ r s, gBlk g r s = Matrix.diagonal (fun i => U i r s))
    (i : M) : (U i)ᴴ * U i = 1 := by
  have hAdj (r s : Qubit) :
      gBlk gᴴ r s = Matrix.diagonal (fun j => (U j)ᴴ r s) := by
    rw [gBlk_conjTranspose, hU, Matrix.diagonal_conjTranspose]
    rfl
  ext r s
  have he := mediatorDiag_block_mul gᴴ g _ _ hAdj hU i r s
  rw [hg] at he
  exact he.symm.trans (by simp [gBlk, Matrix.one_apply])

private theorem weighted_fibres_constant_on_edges
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hDiag : ∀ i, H i i = 0)
    (U : M → CMatrix Qubit Qubit) (K : Qubit → CMatrix M M) (z : Qubit → ℂ)
    (hK : ∀ a i j, i ≠ j → K a i j = z a * H i j)
    (hProbe : ∀ r s : Qubit, InStrictB2L H
      (∑ a : Qubit, (Matrix.diagonal fun i => star (U i s a)) * K a *
        (Matrix.diagonal fun i => U i r a))) :
    ∃ C : CMatrix Qubit Qubit, ∀ i j, H i j ≠ 0 →
      U j * Matrix.diagonal z * (U i)ᴴ = C := by
  choose d f hf using hProbe
  refine ⟨Matrix.of f, fun i j hij => ?_⟩
  have hne : i ≠ j := fun h => hij (h ▸ hDiag j)
  ext r s
  have he := congrFun (congrFun (hf r s) i) j
  simp only [Matrix.sum_apply, Matrix.mul_diagonal, Matrix.diagonal_mul,
    Matrix.add_apply, Matrix.diagonal_apply_ne _ hne, zero_add, Matrix.smul_apply,
    smul_eq_mul, hK _ _ _ hne] at he
  apply mul_right_cancel₀ hij
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    Matrix.of_apply, Fin.sum_univ_two] at he ⊢
  linear_combination he

private theorem ctx_opposite_weighted_grams
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit) :
    let F (q : Qubit) := (gBlk h rB q)ᴴ * gBlk h sB q
    let K (q : Qubit) := (w (q,0) : ℂ) • F 0 + (w (q,1) : ℂ) • F 1
    (∀ q, InStrictB2L H (K q)) ∧
      ∀ g, localLiftA g ∈ ctx.G → ∀ r s : Qubit,
        InStrictB2L H (∑ q : Qubit, (gBlk g s q)ᴴ * K q * gBlk g r q) := by
  intro F K
  let ws (p : Path) := w (p.2,p.1)
  have hωS : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (ws p : ℂ)) := by
    ext ⟨r,s⟩ ⟨u,v⟩
    change ctx.ω.matrix (s,r) (v,u) = _
    rw [hω]
    simp [Matrix.diagonal_apply, ws, Prod.mk.injEq, and_comm]
  have hhS : localLiftA h ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftA h) ∈ ctx.G
    rwa [localLiftA_swap]
  have hKernelS := swap_strict_kernel ctx H hKern
  have hProbe (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G) (r s : Qubit) :
      InStrictB2L H (∑ q : Qubit, (gBlk g s q)ᴴ * K q * gBlk g r q) := by
    have hgS : localLiftB g ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftB g) ∈ ctx.G
      rwa [localLiftB_swap]
    simpa only [Fin.sum_univ_two, K, F, ws] using
      twoSite_active_conj_blocks_in_L ctx.swap H hDiag hNe hKernelS ws hωS h g hhS hgS sB rB r s
  refine ⟨fun q => ?_, hProbe⟩
  have h1 : localLiftA (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) ∈ ctx.G := by
    simpa only [localLiftA_one] using ctx.hG_one
  have hBlock (r s : Qubit) : gBlk (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) r s =
      if r = s then 1 else 0 := by
    ext i j
    by_cases hrs : r = s <;> simp [gBlk, Matrix.one_apply, hrs]
  have he := hProbe 1 h1 q q
  fin_cases q <;> simpa [Fin.sum_univ_two, hBlock] using he

/-- On a connected triangle shadow, a coordinate-controlled passive site
opposite a site with an active column already gives PPT at every depth.
The active gate may have either kind of beta transport. -/
theorem ctx_diagonal_ppt_of_mediatorDiag_siteA_active_siteB
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (qB rB sB : Qubit) (iB jB : Qubit × B) (hijB : iB ≠ jB)
    (hAct : ((gBlk h rB qB)ᴴ * gBlk h sB qB) iB jB ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  let F (q : Qubit) := (gBlk h rB q)ᴴ * gBlk h sB q
  let K (q : Qubit) := (w (q,0) : ℂ) • F 0 + (w (q,1) : ℂ) • F 1
  obtain ⟨hKL, hProbe⟩ := ctx_opposite_weighted_grams ctx H hDiag hNe hKern w hω h hh rB sB
  change (∀ q, InStrictB2L H (K q)) at hKL
  choose d z hz using hKL
  have hKEntry (q : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
      K q i j = z q * H i j := by
    rw [hz]
    simp [Matrix.diagonal_apply_ne _ hij]
  have hDetected : ∃ q, z q ≠ 0 := by
    by_contra! hZero
    have hD : (w (0,0) : ℂ) * w (1,1) - (w (0,1) : ℂ) * w (1,0) ≠ 0 := by
      exact_mod_cast hDet
    have h0 := hKEntry 0 iB jB hijB
    have h1 := hKEntry 1 iB jB hijB
    simp only [hZero, zero_mul, K, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at h0 h1
    apply hAct
    change F qB iB jB = 0
    apply (mul_eq_zero.mp (show ((w (0,0) : ℂ) * w (1,1) - (w (0,1) : ℂ) * w (1,0)) *
        F qB iB jB = 0 from ?_)).resolve_left hD
    fin_cases qB
    · change _ * F 0 iB jB = _
      linear_combination (w (1,1) : ℂ) * h0 - (w (0,1) : ℂ) * h1
    · change _ * F 1 iB jB = _
      linear_combination (w (0,0) : ℂ) * h1 - (w (1,0) : ℂ) * h0
  obtain ⟨q, hq⟩ := hDetected
  apply isPSDProductSum_ppt (oneSitePassiveSepClosureA_sep ctx w hw hω word hMem ρM hρM ?_)
  apply ctx_mediatorDiag_const_column_closure ctx q hDiagA
  intro g hg r i j
  obtain ⟨U, hU⟩ := hDiagA g hg
  have hUB := mediatorDiag_gBlk g U hU
  simp only [hUB, Matrix.diagonal_apply_eq]
  apply constant_column_of_distance_two H hH hConn a b c hab hbc hca (fun k => U k r q) ?_ i j
  intro t u v htu htv
  have hFiber := mediatorDiag_fibre_unitary g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) U hUB
  obtain ⟨C, hC⟩ := weighted_fibres_constant_on_edges H hDiag U K z hKEntry
    (fun r s => by simpa only [hUB, Matrix.diagonal_conjTranspose, Pi.star_apply] using hProbe g hg r s)
  have he := (hC t u htu).trans (hC t v htv).symm
  have he' := congrArg (fun X : CMatrix Qubit Qubit => X * U t) he
  simp only [Matrix.mul_assoc, hFiber, mul_one] at he'
  apply mul_right_cancel₀ hq
  simpa only [Matrix.mul_diagonal] using congrFun (congrFun he' r) q

private theorem left_column_projector_eq_of_opposite_fibres
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (z : Qubit → ℂ) (hz : ‖z 0‖ ≠ ‖z 1‖)
    (hEdge : V * Matrix.diagonal z * Uᴴ = U * Matrix.diagonal z * Vᴴ)
    (r s : Qubit) :
    U r 0 * star (U s 0) = V r 0 * star (V s 0) := by
  let D := Matrix.diagonal z
  have hEq : U * (Dᴴ * D) * Uᴴ = V * (Dᴴ * D) * Vᴴ := by
    have hh := congrArg (fun X : CMatrix Qubit Qubit => Xᴴ * X) hEdge
    simpa only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, ← Matrix.mul_assoc Uᴴ U,
      hU, hV, one_mul] using hh
  have hR (Z : CMatrix Qubit Qubit) (hZ : Z * Zᴴ = 1) :
      (Z * (Dᴴ * D) * Zᴴ) r s =
        (star (z 0) * z 0 - star (z 1) * z 1) * (Z r 0 * star (Z s 0)) +
          (star (z 1) * z 1) * (1 : CMatrix Qubit Qubit) r s := by
    have he := congrFun (congrFun hZ r) s
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at he
    rw [Matrix.mul_apply, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    simp only [Matrix.mul_diagonal, Pi.star_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    linear_combination (star (z 1) * z 1) * he
  have hd : star (z 0) * z 0 - star (z 1) * z 1 ≠ 0 := by
    intro hZero
    have hh := sub_eq_zero.mp hZero
    have hSq : ‖z 0‖ ^ 2 = ‖z 1‖ ^ 2 := by
      simpa only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
        using congrArg Complex.re hh
    exact hz (by nlinarith [norm_nonneg (z 0), norm_nonneg (z 1)])
  have he := congrFun (congrFun hEq r) s
  rw [hR U (mul_eq_one_comm.mp hU), hR V (mul_eq_one_comm.mp hV)] at he
  exact mul_left_cancel₀ hd (add_right_cancel he)

/-- On any connected shadow, including the weighted signed four-cycle,
the unequal-magnitude two-site probe forces scalar Grams on a
coordinate-controlled passive site. -/
theorem ctx_diagonal_ppt_of_mediatorDiag_siteA_unequal_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit) (a b : Qubit × B) (hab : H a b ≠ 0)
    (hContrast :
      let F (q : Qubit) := (gBlk h rB q)ᴴ * gBlk h sB q
      let K (q : Qubit) := (w (q,0) : ℂ) • F 0 + (w (q,1) : ℂ) • F 1
      ‖K 0 a b‖ ≠ ‖K 1 a b‖)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hNe : H ≠ 0 := fun e => hab (by rw [e]; rfl)
  let F (q : Qubit) := (gBlk h rB q)ᴴ * gBlk h sB q
  let K (q : Qubit) := (w (q,0) : ℂ) • F 0 + (w (q,1) : ℂ) • F 1
  obtain ⟨hKL, hProbe⟩ := ctx_opposite_weighted_grams ctx H hDiag hNe hKern w hω h hh rB sB
  change (∀ q, InStrictB2L H (K q)) at hKL
  choose d z hz using hKL
  have hKEntry (q : Qubit) (i j : Qubit × B) (hij : i ≠ j) :
      K q i j = z q * H i j := by
    rw [hz]
    simp [Matrix.diagonal_apply_ne _ hij]
  have hDiff : ‖z 0‖ ≠ ‖z 1‖ := by
    intro he
    apply hContrast
    have hne : a ≠ b := fun e => hab (e ▸ hDiag b)
    change ‖K 0 a b‖ = ‖K 1 a b‖
    rw [hKEntry 0 a b hne, hKEntry 1 a b hne, norm_mul, norm_mul, he]
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G) (r s : Qubit) :
      ∃ c : ℂ, (gBlk g r 0)ᴴ * gBlk g s 0 = c • 1 := by
    obtain ⟨U, hU⟩ := hDiagA g hg
    have hUB := mediatorDiag_gBlk g U hU
    have hFiber := mediatorDiag_fibre_unitary g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) U hUB
    obtain ⟨C, hC⟩ := weighted_fibres_constant_on_edges H hDiag U K z hKEntry
      (fun r s => by simpa only [hUB, Matrix.diagonal_conjTranspose, Pi.star_apply] using hProbe g hg r s)
    have hConst (i : Qubit × B) :
        U a s 0 * star (U a r 0) = U i s 0 * star (U i r 0) := by
      induction hConn a i with
      | refl => rfl
      | @tail j k _ hEdge ih =>
        exact ih.trans (left_column_projector_eq_of_opposite_fibres (U j) (U k) (hFiber j)
          (hFiber k) z hDiff ((hC j k hEdge.2).trans
            (hC k j (graphAdj_symm H hH hEdge).2).symm) s r)
    refine ⟨star (U a r 0) * U a s 0, ?_⟩
    rw [hUB, hUB, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases he : i = j
    · subst j
      simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
        mul_one, one_mul, Pi.mul_apply, Pi.star_apply, mul_comm] using (hConst i).symm
    · simp [he]
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρM hρM
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨u, hu⟩ := hGram g hg 0 0
  obtain ⟨v, hv⟩ := hGram g hg 0 1
  obtain ⟨t, ht⟩ := hGram gᴴ hAdj 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at ht
  exact ⟨u, v, t, hu, hv, ht⟩

private theorem output_matUnit_entry {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (i j : M) (r s : Path) :
    partialTraceRight (W * (ω ⊗ₖ matUnit j i) * Wᴴ) r s =
      ∑ k : M, ∑ p : Path, ∑ q : Path, W (r,k) (p,j) * ω p q * star (W (s,k) (q,i)) := by
  simp only [partialTraceRight, Matrix.mul_apply,
    Fintype.sum_prod_type (α₁ := Path) (α₂ := M), Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, matUnit]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_comm (f := fun p q => W (r,k) (p,j) * ω p q * star (W (s,k) (q,i)))]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro m _ hm
      simp [hm]
    · simp
  · intro m _ hm
    suffices hz : (∑ p : Path, ∑ n : M, W (r,k) (p,n) *
        (ω p q * (if n = j ∧ m = i then 1 else 0))) = 0 by rw [hz, zero_mul]
    simp [hm]
  · simp

private theorem ctx_matter_matUnit_edge_ratio
    (ctx : QuantumContext B) (H : CMatrix (Qubit × B) (Qubit × B))
    (hDiag : ∀ i, H i i = 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (i j a b : Qubit × B) (hij : i ≠ j) (hab : a ≠ b) (r s : Path) :
    H a b * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ) r s =
    H i j * partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ) r s := by
  let Q : CMatrix Path Path := Matrix.single (s.1,r.2) (r.1,s.2) 1
  let P := HeadlineShadowGQuantumB2Ge3Closure.pullbackPTEffect ctx.ω.matrix Q W
  by_cases he : H = 0
  · simp [he]
  · obtain ⟨d, z, hz⟩ :=
      HeadlineShadowGQuantumB2Ge3Closure.ctx_pullbackPTEffect_in_strictB2L
        ctx H hDiag he hKern W hW Q
    have hRead (u v : Qubit × B) :
        P u v = partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit v u) * Wᴴ) r s := by
      have hh := HeadlineShadowGQuantumB2Ge3Closure.trace_pullbackPTEffect ctx.ω.matrix Q W (matUnit v u)
      simpa [P, Q, trace_mul_matUnit, Matrix.trace_single_mul, Classification.partialTranspose] using hh
    change P = Matrix.diagonal d + z • H at hz
    rw [← hRead i j, ← hRead a b, hz]
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ hab,
      zero_add, Matrix.smul_apply, smul_eq_mul]
    ring

omit [Nonempty B] in
private theorem output_matUnit_fibre_composition
    (ω : CMatrix Path Path)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hU : ∀ a c, gBlk g a c = Matrix.diagonal (fun i => U i a c))
    (i j : Qubit × B) (rB sB : Qubit) :
    let X := matUnit j i
    let W := localLiftB h * localLiftA g
    let A := (partialTraceRight (localLiftB h * (ω ⊗ₖ X) * (localLiftB h)ᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
    (partialTraceRight (W * (ω ⊗ₖ X) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB)) = U j * A * (U i)ᴴ := by
  intro X W A
  ext r s
  change partialTraceRight (W * (ω ⊗ₖ matUnit j i) * Wᴴ) (r,rB) (s,sB) = _
  rw [output_matUnit_entry]
  have hW (p : Path) (t b : Qubit) (l m : Qubit × B) :
      W ((t,b),l) (p,m) = U m t p.1 * gBlk h b p.2 l m := by
    obtain ⟨p,q⟩ := p
    change (localLiftB h * localLiftA g) ((t,b),l) ((p,q),m) = _
    rw [HeadlineShadowGQuantumB2FourVertexClose.localLiftB_mul_localLiftA_apply,
      hU, Matrix.mul_diagonal, mul_comm]
  let L (k : Qubit × B) (a c : Qubit) : ℂ :=
    ∑ b : Qubit, ∑ d : Qubit, gBlk h rB b k j * ω (a,b) (c,d) * star (gBlk h sB d k i)
  have hLift (p : Path) (a b : Qubit) (l m : Qubit × B) :
      localLiftB h ((a,b),l) (p,m) = if a = p.1 then gBlk h b p.2 l m else 0 := by
    rcases p with ⟨t,u⟩
    exact HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply h a b t u l m
  have hA (a c : Qubit) : A a c = ∑ k, L k a c := by
    dsimp only [A, X, Matrix.submatrix_apply]
    rw [output_matUnit_entry]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [hLift]
    rw [Finset.sum_eq_single a]
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Fintype.sum_prod_type, Finset.sum_eq_single c]
      · simp
      · intro t _ ht
        simp [Ne.symm ht]
      · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  have hSpread : (U j * A * (U i)ᴴ) r s =
      ∑ k, ∑ c : Qubit, ∑ a : Qubit, U j r a * L k a c * star (U i s c) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hA]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine (Finset.sum_congr rfl fun c _ => Finset.sum_comm).trans Finset.sum_comm
  change _ = (U j * A * (U i)ᴴ) r s
  rw [hSpread]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [hW, star_mul', L]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [Fin.sum_univ_two]
  ring

/-- A full-rank native cross probe locks the entire matter fibre of a
coordinate-controlled site on a connected triangle shadow. The preparation
may have mixed product form or rank-two Type II form. -/
theorem ctx_ppt_of_mediatorDiag_siteA_invertible_cross_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit)
    (hProbe : IsUnit ((partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply isPSDProductSum_ppt
  apply HeadlineShadowGQuantumB2FourVertexClose.oneSite_productLocalA_sep _
    (isPSDProductSum_of_separable ctx.hSep) word ?_ ρM hρM
  intro g hg
  have hgG := hMem (.siteA g) hg
  obtain ⟨U, hU⟩ := hDiagA g hgG
  have hUB := mediatorDiag_gBlk g U hU
  have hFiber := mediatorDiag_fibre_unitary g (localLiftA_unitary_left g (ctx.hG_unit _ hgG).1) U hUB
  let E (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (i j : Qubit × B) :
      CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
  let V := localLiftB h
  let W := V * localLiftA g
  have hW : W ∈ ctx.G := ctx.hG_mul V hh _ hgG
  have hE (L : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hL : L ∈ ctx.G)
      (i j : Qubit × B) (hij : H i j ≠ 0) :
      H a b • E L i j = H i j • E L a b := by
    ext r s
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern L hL i j a b
      (fun e => hij (e ▸ hDiag j)) (fun e => hab (e ▸ hDiag b)) (r,rB) (s,sB)
  have hAct (i j : Qubit × B) : E W i j = U j * E V i j * (U i)ᴴ :=
    output_matUnit_fibre_composition ctx.ω.matrix g h U hUB i j rB sB
  have hEdge (i j : Qubit × B) (hij : H i j ≠ 0) :
      U j * E V a b * (U i)ᴴ = E W a b := by
    have he := hE W hW i j hij
    rw [hAct, ← Matrix.smul_mul, ← Matrix.mul_smul, hE V hh i j hij,
      Matrix.mul_smul, Matrix.smul_mul] at he
    exact smul_right_injective (CMatrix Qubit Qubit) hij he
  have hConst := constant_column_of_distance_two H hH hConn a b c hab hbc hca U (by
    intro i j k hij hik
    have he := (hEdge i j hij).trans (hEdge i k hik).symm
    have he' := congrArg (fun X : CMatrix Qubit Qubit => X * U i) he
    simp only [Matrix.mul_assoc, hFiber i, mul_one] at he'
    exact hProbe.mul_right_cancel he')
  refine ⟨U a, 1, ?_⟩
  ext ⟨r,i⟩ ⟨s,j⟩
  by_cases hij : i = j
  · subst j
    simp [hU, hConst i a, Matrix.kroneckerMap_apply]
  · simp [hU, hij, Matrix.kroneckerMap_apply]

theorem ctx_diagonal_not_gie_of_mediatorDiag_siteA_active_siteB
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (qB rB sB : Qubit) (iB jB : Qubit × B) (hijB : iB ≠ jB)
    (hAct : ((gBlk h rB qB)ᴴ * gBlk h sB qB) iB jB ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_diagonal_ppt_of_mediatorDiag_siteA_active_siteB ctx H hH hDiag hConn
    a b c hab hbc hca hKern w hw hω hDet hDiagA h hh qB rB sB iB jB hijB hAct word hMem ρM.matrix ρM.positive

theorem ctx_diagonal_not_gie_of_mediatorDiag_siteA_unequal_probe
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit) (a b : Qubit × B) (hab : H a b ≠ 0)
    (hContrast :
      let F (q : Qubit) := (gBlk h rB q)ᴴ * gBlk h sB q
      let K (q : Qubit) := (w (q,0) : ℂ) • F 0 + (w (q,1) : ℂ) • F 1
      ‖K 0 a b‖ ≠ ‖K 1 a b‖)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_diagonal_ppt_of_mediatorDiag_siteA_unequal_probe ctx H hH hDiag hConn
    hKern w hw hω hDiagA h hh rB sB a b hab hContrast word hMem ρM.matrix ρM.positive

theorem ctx_not_gie_of_mediatorDiag_siteA_invertible_cross_probe
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit)
    (hProbe : IsUnit ((partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_ppt_of_mediatorDiag_siteA_invertible_cross_probe ctx H hH hDiag hConn
    a b c hab hbc hca hKern hDiagA h hh rB sB hProbe word hMem ρM.matrix ρM.positive

open HeadlineShadowGQuantumB2FourVertexClose (ActiveSliceFormGen invSectorP)
open HeadlineShadowGQuantumB2FourVertexCore (localA_r2_typeI_adj_slice_grams_in_L)

private theorem active_row_cross_anticomm_of_sector_flip
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hFlip : F.W * G * F.Wᴴ = -G) (r : Qubit) :
    let D := F.V0 * G * F.V0ᴴ
    let R := gBlk g r 0 * (gBlk g r 1)ᴴ
    D * R + R * D = 0 := by
  intro D R
  have hW : G * F.W = -(F.W * G) := by
    have he := congrArg (· * F.W) hFlip
    simpa only [Matrix.mul_assoc, F.hW_l, mul_one, Matrix.neg_mul, neg_neg] using
      congrArg Neg.neg he.symm
  have hP (t : Qubit) : G * invSectorP G t = invSectorP G t * G := by
    fin_cases t <;>
      simp [invSectorP, Matrix.add_mul,
        Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, add_comm]
  have hV : D * F.V0 = F.V0 * G := by
    simp only [D, Matrix.mul_assoc, F.hV0_l, mul_one]
  have hD : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hG.eq,
      Matrix.mul_assoc]
  have hTransport (t : Qubit) : D * (F.V0 * invSectorP G t) = (F.V0 * invSectorP G t) * G := by
    rw [← Matrix.mul_assoc, hV, Matrix.mul_assoc, hP, Matrix.mul_assoc]
  have h0 : D * gBlk g r 0 = gBlk g r 0 * G := by
    rw [F.hBlk0 r]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hTransport]
  have h1 : D * gBlk g r 1 = -(gBlk g r 1 * G) := by
    have hT (t : Qubit) :
        D * (F.V0 * invSectorP G t * F.W) = -(F.V0 * invSectorP G t * F.W * G) := by
      rw [← Matrix.mul_assoc D, hTransport, Matrix.mul_assoc, hW, Matrix.mul_neg]
      simp only [Matrix.mul_assoc]
    rw [F.hBlk1 r]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hT, smul_neg,
      neg_add_rev]
    abel
  have h1' : (gBlk g r 1)ᴴ * D = -(G * (gBlk g r 1)ᴴ) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_neg, hD, hG.eq] using
      congrArg Matrix.conjTranspose h1
  dsimp only [R]
  rw [← Matrix.mul_assoc D, h0, Matrix.mul_assoc, Matrix.mul_assoc, h1', Matrix.mul_neg,
    add_neg_cancel]

private theorem strictB2_anticommuting_row_is_diagonal
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H R : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hHsq : H * H = 1)
    (hL : InStrictB2L H R) (hAnti : H * R + R * H = 0) :
    ∀ i j, i ≠ j → R i j = 0 := by
  obtain ⟨d, z, rfl⟩ := hL
  let k := Classical.arbitrary M
  have he := congrFun (congrFun hAnti k) k
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hHsq,
    Matrix.add_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, hDiag, zero_mul, mul_zero,
    Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, zero_add, Matrix.zero_apply] at he
  have hz : z = 0 := by
    have h : (2 : ℂ) * z = 0 := by linear_combination he
    exact (mul_eq_zero.mp h).resolve_left (by norm_num)
  intro i j hij
  simp [hz, Matrix.diagonal_apply_ne _ hij]

/-- A sector-flipping active beta gate with transported axis on the shadow
line is excluded even at antipodal phases. For that branch the two row
probes are diagonal by anticommutation, so the population obstruction applies. -/
theorem ctx_connected_involution_beta_flip_shadow_line_false
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hHsq : H * H = 1) (hConn : IsConnectedGraph H)
    (hCard : 3 ≤ Fintype.card (Qubit × B)) (a b : Qubit × B) (hab : H a b ≠ 0)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hGh : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGs : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hMarg : ∀ i j : Qubit, matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p : ℂ) else (q : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hFlip : F.W * (Matrix.diagonal d + γ • H) * F.Wᴴ = -(Matrix.diagonal d + γ • H))
    (hAxis : ∃ z : ℂ, F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ = z • H)
    (hRow : ∀ r, InStrictB2L H (gBlk g r 0 * (gBlk g r 1)ᴴ)) : False := by
  let G := Matrix.diagonal d + γ • H
  obtain ⟨z, hz⟩ := hAxis
  by_cases hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0
  · have hzNe : z ≠ 0 := by
      intro hZero
      have hf := congrArg (fun X : CMatrix (Qubit × B) (Qubit × B) => F.V0ᴴ * X * F.V0) hz
      have hu (X : CMatrix (Qubit × B) (Qubit × B)) : F.V0ᴴ * (F.V0 * X) = X := by
        rw [← Matrix.mul_assoc, F.hV0_l, one_mul]
      have hGzero : G = 0 := by
        simpa only [G, hZero, zero_smul, Matrix.mul_zero, Matrix.zero_mul,
          Matrix.mul_assoc, hu, F.hV0_l, mul_one] using hf
      have hEq : G * G = 1 := hGs
      rw [hGzero, zero_mul] at hEq
      exact zero_ne_one hEq
    have hD (r : Qubit) : ∀ i j, i ≠ j → (gBlk g r 0 * (gBlk g r 1)ᴴ) i j = 0 := by
      have he := active_row_cross_anticomm_of_sector_flip G hGh g F hFlip r
      dsimp only at he
      change F.V0 * G * F.V0ᴴ = z • H at hz
      rw [hz, Matrix.smul_mul, Matrix.mul_smul, ← smul_add] at he
      apply strictB2_anticommuting_row_is_diagonal H _ hDiag hHsq (hRow r)
      apply smul_right_injective (CMatrix (Qubit × B) (Qubit × B)) hzNe
      simpa only [smul_zero] using he
    exact ctx_connected_beta_both_row_diagonal_antipodal_false_A ctx hCard H hDiag hConn a b hab d γ hγ
      hGh hGs hH hKern g hg F hIP hBeta hAnti (hD 0) (hD 1) p q hp hq hpq hMarg
  · exact HeadlineShadowGQuantumB2Ge3Closure.beta_sector_flip_nonantipodal_shadow_transport_false
      H hDiag hConn hHsq G hGh hGs g F hIP hAnti hFlip ⟨0,z,by simpa using hz⟩ hRow

open HeadlineShadowGQuantumB2FourVertexCore (IsPassiveColSlice)
open HeadlineShadowGQuantumB2Ge3Closure (both_passive_columns_factorization)

private theorem unit_scaled_vec_projectors
    (u v : Qubit → ℂ) (x y : ℂ) (hx : x ≠ 0)
    (hu : ∑ r, ‖u r‖ ^ 2 = 1) (hv : ∑ r, ‖v r‖ ^ 2 = 1)
    (hEq : ∀ r, x * u r = y * v r) (r s : Qubit) :
    star (u r) * u s = star (v r) * v s := by
  have hScale : ∑ t : Qubit, ‖x * u t‖ ^ 2 = ∑ t : Qubit, ‖y * v t‖ ^ 2 :=
    Finset.sum_congr rfl (fun t _ => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hEq t))
  simp only [norm_mul, mul_pow, ← Finset.mul_sum, hu, hv, mul_one] at hScale
  have hNorm : star x * x = star y * y := by
    simp only [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, hScale]
  have he := congrArg₂ (fun p q : ℂ => star p * q) (hEq r) (hEq s)
  simp only [star_mul'] at he
  apply mul_left_cancel₀ (mul_ne_zero (star_ne_zero.mpr hx) hx)
  calc
    (star x * x) * (star (u r) * u s) = (star x * star (u r)) * (x * u s) := by ring
    _ = (star y * star (v r)) * (y * v s) := he
    _ = (star x * x) * (star (v r) * v s) := by rw [hNorm]; ring

private theorem passive_edge_probe_factorization
    {M : Type*} [Fintype M] [DecidableEq M]
    (w : Path → ℝ) (g h : CMatrix (Qubit × M) (Qubit × M))
    (V : Qubit → CMatrix M M) (u : Qubit → M → Qubit → ℂ)
    (hBlk : ∀ a r, gBlk g r a = V a * Matrix.diagonal (fun i => u a i r))
    (rh sh : Qubit) (i j : M) :
    let W := localLiftB h * localLiftA g
    let E := (partialTraceRight
        (W * (Matrix.diagonal (fun p => (w p : ℂ)) ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rh)) (fun s => (s,sh))
    let U (k : M) : CMatrix Qubit Qubit := Matrix.of (fun r a => u a k r)
    let K (a : Qubit) := (V a)ᴴ *
      (∑ b : Qubit, (w (a,b) : ℂ) • ((gBlk h sh b)ᴴ * gBlk h rh b)) * V a
    E = U j * Matrix.diagonal (fun a => K a i j) * (U i)ᴴ := by
  intro W E U K
  ext r s
  dsimp only [E, W, Matrix.submatrix_apply]
  rw [HeadlineShadowGQuantumB2FourVertexClose.partialTraceRight_localLiftB_mul_localLiftA_diag_entry,
    trace_mul_matUnit, Matrix.mul_apply]
  have hb (a : Qubit) :
      ((gBlk g s a)ᴴ * (∑ b : Qubit, (w (a,b) : ℂ) • ((gBlk h sh b)ᴴ * gBlk h rh b)) *
        gBlk g r a) i j = star (u a i s) * K a i j * u a j r := by
    rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
    have hAssoc : ((Matrix.diagonal (fun k => star (u a k s)) * (V a)ᴴ) *
        (∑ t : Qubit, (w (a,t) : ℂ) • ((gBlk h sh t)ᴴ * gBlk h rh t))) *
        (V a * Matrix.diagonal (fun k => u a k r)) =
          (Matrix.diagonal (fun k => star (u a k s)) * K a) *
            Matrix.diagonal (fun k => u a k r) := by simp only [K, Matrix.mul_assoc]
    simp only [Pi.star_def, hAssoc]
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [Matrix.sum_apply, hb, Matrix.mul_diagonal, Matrix.conjTranspose_apply, U,
    Matrix.of_apply]
  simp only [Fin.sum_univ_two]
  ring

/-- For a both-passive gate, any invertible two-site matrix-unit probe
on one shadow edge forces its column Grams to be scalar. Both passive
mediator transports may be arbitrary unitaries. -/
theorem ctx_passive_column_grams_scalar_of_invertible_twoSite_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hPass : ∀ q, IsPassiveColSlice g q) (rh sh : Qubit)
    (hProbe :
      let W := localLiftB h * localLiftA g
      IsUnit ((partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
        (fun r => (r,rh)) (fun s => (s,sh)))) :
    ∀ q r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let M := Qubit × B
  let W := localLiftB h * localLiftA g
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
  obtain ⟨V, u, hV, hNorm, hBlk, _⟩ :=
    both_passive_columns_factorization g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) hPass
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  let E (i j : M) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rh)) (fun s => (s,sh))
  let K (q : Qubit) := (V q)ᴴ *
      (∑ t : Qubit, (w (q,t) : ℂ) • ((gBlk h sh t)ᴴ * gBlk h rh t)) * V q
  let D (i j : M) : CMatrix Qubit Qubit := Matrix.diagonal (fun q => K q i j)
  have hFactor (i j : M) : E i j = U j * D i j * (U i)ᴴ := by
    simp only [E, hω]
    exact passive_edge_probe_factorization w g h V u hBlk rh sh i j
  have hEq (i j : M) (hij : H i j ≠ 0) : H a b • E i j = H i j • E a b := by
    ext r s
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j a b
      (fun he => hij (he ▸ hDiag j)) (fun he => hab (he ▸ hDiag b)) (r,rh) (s,sh)
  have hUnit (i j : M) (hij : H i j ≠ 0) : IsUnit (E i j) := by
    change IsUnit (E a b) at hProbe
    have hAux := congrArg Matrix.det (hEq i j hij)
    rw [Matrix.det_smul, Matrix.det_smul] at hAux
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero] at hProbe ⊢
    intro he
    rw [he, mul_zero] at hAux
    exact (mul_ne_zero (pow_ne_zero _ hij) hProbe) hAux.symm
  have hTransport (i j : M) (hij : H i j ≠ 0) :
      IsUnit (D i j) ∧ IsUnit ((U i)ᴴ) := by
    have he := hUnit i j hij
    rw [hFactor] at he
    exact ⟨isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left he), isUnit_of_mul_isUnit_right he⟩
  intro q r s
  have hConst : ∀ i j : M, star (u q i r) * u q i s = star (u q j r) * u q j s := by
    apply constant_column_of_distance_two H hH hConn a b c hab hbc hca
    intro i j k hij hik
    have he := calc
      H i k • E i j = (H i k * (H a b)⁻¹) • (H a b • E i j) := by
        rw [smul_smul, mul_assoc, inv_mul_cancel₀ hab, mul_one]
      _ = (H i k * (H a b)⁻¹) • (H i j • E a b) := by rw [hEq i j hij]
      _ = (H i j * (H a b)⁻¹) • (H i k • E a b) := by
        simp only [smul_smul, mul_right_comm]
        rw [mul_comm (H i k) (H i j)]
      _ = H i j • E i k := by
        rw [← hEq i k hik, smul_smul, mul_assoc, inv_mul_cancel₀ hab, mul_one]
    rw [hFactor i j, hFactor i k] at he
    simp only [← Matrix.smul_mul] at he
    have he' := (hTransport i j hij).2.mul_right_cancel he
    have hx : H i k * K q i j ≠ 0 := by
      apply mul_ne_zero hik
      have hD := Matrix.isUnit_diagonal.mp (hTransport i j hij).1
      have hq := (Pi.isUnit_iff.mp hD) q
      exact isUnit_iff_ne_zero.mp hq
    apply unit_scaled_vec_projectors (u q j) (u q k) _ (H i j * K q i k) hx (hNorm q j) (hNorm q k) _ r s
    intro t
    have ht := congrFun (congrFun he' t) q
    simp only [Matrix.smul_apply, Matrix.mul_diagonal, U, Matrix.of_apply, D, smul_eq_mul] at ht
    linear_combination ht
  refine ⟨star (u q a r) * u q a s, ?_⟩
  rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V q)ᴴ (V q), (hV q).1, one_mul,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases hij : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Pi.mul_apply, Pi.star_apply] using hConst i a
  · simp [hij]

open HeadlineShadowGQuantumB2ConnectedGe3
  (tiltedGt tiltedGtPerp tiltedGt_sq tiltedGtPerp_sq tiltedGt_anticomm_perp
   weightedSignedC4Zbip_sq weightedSignedC4Zbip_anticomm_H)

private def matBracket {M : Type*} [Fintype M] (A B : CMatrix M M) : CMatrix M M :=
  A * B - B * A

private theorem shadow_bracket_eq_zero_of_commute
    {M : Type*} [Fintype M] [DecidableEq M]
    (H Z : CMatrix M M) (hHsq : H * H = 1) (hZsq : Z * Z = 1)
    (hZH : Z * H = -(H * Z)) (hZd : ∀ d : M → ℂ, Commute Z (Matrix.diagonal d))
    (A B : CMatrix M M) (hA : InStrictB2L H A) (hB : InStrictB2L H B)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hComm : Commute (matBracket A B) (Matrix.diagonal d + γ • H)) :
    matBracket A B = 0 := by
  obtain ⟨u, α, rfl⟩ := hA
  obtain ⟨v, β, rfl⟩ := hB
  let L := Matrix.diagonal (fun i => β * u i - α * v i)
  have hL : L = β • Matrix.diagonal u - α • Matrix.diagonal v := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [L]
    · simp [L, Matrix.diagonal_apply_ne _ he]
  have huv : Matrix.diagonal u * Matrix.diagonal v = Matrix.diagonal v * Matrix.diagonal u := by
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  let C := matBracket (Matrix.diagonal u + α • H) (Matrix.diagonal v + β • H)
  have hC : C = L * H - H * L := by
    simp only [C, matBracket, hL, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_add, smul_smul, huv, mul_comm α β, Matrix.mul_sub, Matrix.sub_mul]
    abel
  have hHC : H * C = -(C * H) := by
    rw [hC]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, hHsq, mul_one]
    rw [← Matrix.mul_assoc H H, hHsq, one_mul]
    abel
  have hZC : Z * C = -(C * Z) := by
    rw [hC, Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Z L, (hZd _).eq,
      Matrix.mul_assoc, hZH, Matrix.mul_neg,
      ← Matrix.mul_assoc Z H, hZH, Matrix.neg_mul, Matrix.mul_assoc, (hZd _).eq,
      ← Matrix.mul_assoc H L Z]
    change -(L * (H * Z)) - -(H * L * Z) = -(L * H * Z - H * L * Z)
    rw [← Matrix.mul_assoc L H Z]
    abel
  let P := Matrix.diagonal d
  have hCom : (C * P - P * C) + γ • (C * H - H * C) = 0 := by
    have hEq := sub_eq_zero.mpr hComm.eq
    change C * (P + γ • H) - (P + γ • H) * C = 0 at hEq
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, smul_sub] at hEq ⊢
    calc
      _ = (C * P + γ • (C * H)) - (P * C + γ • (H * C)) := by abel
      _ = 0 := hEq
  have hZPH : Z * (C * P - P * C) = -((C * P - P * C) * Z) := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Z, hZC, Matrix.neg_mul,
      show Z * P = P * Z from (hZd d).eq]
    simp only [Matrix.mul_assoc, show Z * P = P * Z from (hZd d).eq, hZC, Matrix.mul_neg]
    abel
  have hZHH : Z * (C * H - H * C) = (C * H - H * C) * Z := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, ← Matrix.mul_assoc Z, hZC, hZH, Matrix.neg_mul]
    simp only [Matrix.mul_assoc, hZC, hZH, Matrix.mul_neg, neg_neg]
  have h := congrArg (fun X : CMatrix M M => Z * X * Z) hCom
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hZPH, hZHH,
    Matrix.zero_mul, Matrix.mul_zero, Matrix.neg_mul, Matrix.mul_assoc, hZsq, mul_one] at h
  have hh : (2 * γ) • (C * H - H * C) = 0 := by
    have hSum := congrArg₂ (· + ·) hCom h
    change ((C * P - P * C) + γ • (C * H - H * C)) +
      (- (C * P - P * C) + γ • (C * H - H * C)) = (0 : CMatrix M M) + 0 at hSum
    rw [two_mul, add_smul]
    calc
      _ = ((C * P - P * C) + γ • (C * H - H * C)) +
        (-(C * P - P * C) + γ • (C * H - H * C)) := by abel
      _ = 0 := by simpa only [add_zero] using hSum
  have hz : C * H - H * C = 0 := by
    apply smul_right_injective (CMatrix M M) (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) hγ)
    simpa only [smul_zero] using hh
  rw [hHC, sub_neg_eq_add, ← two_smul ℂ] at hz
  have hZero : C * H = 0 := by
    apply smul_right_injective (CMatrix M M) (by norm_num : (2 : ℂ) ≠ 0)
    simpa only [smul_zero] using hz
  change C = 0
  calc
    C = (C * H) * H := by rw [Matrix.mul_assoc, hHsq, mul_one]
    _ = 0 := by rw [hZero, zero_mul]

private theorem pauli_population_entry
    {M : Type*} [Fintype M] [DecidableEq M]
    (D T Z Y E : CMatrix M M) (hD : D * D = 1) (hT : T * T = 1)
    (hDT : D * T = -(T * D)) (hDY : Commute D Y) (hTY : Commute T Y)
    (ct st p q r s : ℂ) (hMass : p + q = 1) (hNorm : r + s = 1)
    (hZ : Z = ct • D - st • T)
    (e : ℂ) (hE : E = (1 / 2 : ℂ) • ((1 + e • Z) * Y)) :
    (p * r) • E + (p * s) • (D * E * D) + (q * s) • (T * E * T) +
        (q * r) • (T * D * E * D * T) =
      (1 / 2 : ℂ) • ((1 + e • (((p - q) * ct) • D - ((p - q) * (r - s) * st) • T)) * Y) := by
  have hTD : T * D = -(D * T) := by rw [hDT, neg_neg]
  have hDflip : D * (T * D) = -T := by rw [← Matrix.mul_assoc, hDT, Matrix.neg_mul, Matrix.mul_assoc, hD, mul_one]
  have hTflip : T * (D * T) = -D := by rw [← Matrix.mul_assoc, hTD, Matrix.neg_mul, Matrix.mul_assoc, hT, mul_one]
  have hMoveD (A : CMatrix M M) : D * (A * Y) * D = D * A * D * Y := by
    rw [← Matrix.mul_assoc D A Y, Matrix.mul_assoc (D * A), hDY.symm.eq, ← Matrix.mul_assoc]
  have hMoveT (A : CMatrix M M) : T * (A * Y) * T = T * A * T * Y := by
    rw [← Matrix.mul_assoc T A Y, Matrix.mul_assoc (T * A), hTY.symm.eq, ← Matrix.mul_assoc]
  have hd (x y : ℂ) : D * (1 + (x • D + y • T)) * D = 1 + (x • D - y • T) := by
    simp only [Matrix.mul_add, Matrix.add_mul, mul_one, hD, Matrix.mul_smul, Matrix.smul_mul,
      one_mul, Matrix.mul_assoc, hDflip, smul_neg, sub_eq_add_neg]
  have ht (x y : ℂ) : T * (1 + (x • D + y • T)) * T = 1 + ((-x) • D + y • T) := by
    simp only [Matrix.mul_add, Matrix.add_mul, mul_one, hT, Matrix.mul_smul, Matrix.smul_mul,
      one_mul, Matrix.mul_assoc, hTflip, smul_neg, neg_smul]
  have hE' : E = (1 / 2 : ℂ) • ((1 + ((e * ct) • D + (-(e * st)) • T)) * Y) := by
    rw [hE, hZ, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, neg_smul]
  have hDD :
      D * E * D = (1 / 2 : ℂ) • ((1 + ((e * ct) • D + (e * st) • T)) * Y) := by
    rw [hE', Matrix.mul_smul, Matrix.smul_mul, hMoveD, hd, neg_smul, sub_neg_eq_add]
  have hTT :
      T * E * T = (1 / 2 : ℂ) • ((1 + ((-(e * ct)) • D + (-(e * st)) • T)) * Y) := by
    rw [hE', Matrix.mul_smul, Matrix.smul_mul, hMoveT, ht]
  have hTD2 :
      T * D * E * D * T = (1 / 2 : ℂ) • ((1 + ((-(e * ct)) • D + (e * st) • T)) * Y) := by
    rw [Matrix.mul_assoc T D E, Matrix.mul_assoc T, hDD, Matrix.mul_smul, Matrix.smul_mul, hMoveT, ht]
  have hOne : p * r + p * s + q * s + q * r = 1 := by
    calc
      _ = (p + q) * (r + s) := by ring
      _ = 1 := by rw [hMass, hNorm, one_mul]
  rw [hTD2, hTT, hDD, hE']
  simp only [Matrix.add_mul, Matrix.sub_mul, Matrix.smul_mul, one_mul, smul_add, smul_sub, smul_smul]
  match_scalars
  · linear_combination (1 / 2 : ℂ) * hOne
  · linear_combination ((e * ct * (p - q)) / 2) * hNorm
  · ring

private theorem matrix_conj_mul {M : Type*} [Fintype M] [DecidableEq M]
    (V A B : CMatrix M M) (hV : V * Vᴴ = 1) :
    (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * (A * B) * V := by
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ, hV, one_mul]

private theorem signedC4_pop_shadow_bracket_obstruction
    (cs sn ct st : ℝ) (hcs : cs ^ 2 + sn ^ 2 = 1)
    (hcsNe : cs ≠ 0) (hsnNe : sn ≠ 0) (hct : ct ^ 2 + st ^ 2 = 1)
    (p q r s : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hrs : r + s = 1)
    (d : Fin 4 → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (V : CMatrix (Fin 4) (Fin 4)) (hV : Vᴴ * V = 1)
    (hAxis : V * (Matrix.diagonal d + γ • weightedSignedC4H cs sn) * Vᴴ =
      tiltedGt cs sn ct st)
    (hPop : ∀ k : Fin 4,
      let D := tiltedGt cs sn ct st
      let T := tiltedGtPerp cs sn ct st
      let E := Matrix.single k k (1 : ℂ)
      InStrictB2L (weightedSignedC4H cs sn)
        (Vᴴ * (((p * r : ℝ) : ℂ) • E + ((p * s : ℝ) : ℂ) • (D * E * D) +
          ((q * s : ℝ) : ℂ) • (T * E * T) + ((q * r : ℝ) : ℂ) • (T * D * E * D * T)) * V)) :
    False := by
  let H := weightedSignedC4H cs sn
  let Z := weightedSignedC4Zbip
  let D := tiltedGt cs sn ct st
  let T := tiltedGtPerp cs sn ct st
  let E (k : Fin 4) : CMatrix (Fin 4) (Fin 4) := Matrix.single k k 1
  let Y (k : Fin 4) := E k + H * E k * H
  let N := (((p - q) * ct : ℝ) : ℂ) • D - (((p - q) * (r - s) * st : ℝ) : ℂ) • T
  let X (k : Fin 4) := ((p * r : ℝ) : ℂ) • E k + ((p * s : ℝ) : ℂ) • (D * E k * D) +
    ((q * s : ℝ) : ℂ) • (T * E k * T) + ((q * r : ℝ) : ℂ) • (T * D * E k * D * T)
  have hZsq : Z * Z = 1 := weightedSignedC4Zbip_sq
  have hHsq : H * H = 1 := weightedSignedC4H_sq cs sn hcs
  have hDsq : D * D = 1 := tiltedGt_sq cs sn ct st hcs hct
  have hTsq : T * T = 1 := tiltedGtPerp_sq cs sn ct st hcs hct
  have hZH : Z * H = -(H * Z) :=
    eq_neg_of_add_eq_zero_left (weightedSignedC4Zbip_anticomm_H cs sn)
  have hDT : D * T = -(T * D) := eq_neg_of_add_eq_zero_left (tiltedGt_anticomm_perp cs sn ct st hcs)
  have hZd (a : Fin 4 → ℂ) : Commute Z (Matrix.diagonal a) := by
    show Z * Matrix.diagonal a = Matrix.diagonal a * Z
    simp only [Z, weightedSignedC4Zbip, Matrix.diagonal_mul_diagonal, mul_comm]
  have hZH' : H * Z = -(Z * H) := by rw [hZH, neg_neg]
  have hYH (k : Fin 4) : Commute H (Y k) := by
    change H * (E k + H * E k * H) = (E k + H * E k * H) * H
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc, hHsq, mul_one]
    rw [← Matrix.mul_assoc H H, hHsq, one_mul]
    abel
  have hZY (k : Fin 4) (e : ℂ) (hZk : Z * E k = e • E k) :
      Z * Y k = e • (E k - H * E k * H) := by
    simp only [Y, Matrix.mul_add, ← Matrix.mul_assoc Z, hZH, Matrix.neg_mul,
      Matrix.mul_assoc, hZk, Matrix.smul_mul, Matrix.mul_smul, smul_sub]
    abel
  have hYZ (k : Fin 4) (e : ℂ) (hZk : Z * E k = e • E k)
      (hEk : E k * Z = e • E k) : Commute Z (Y k) := by
    show Z * Y k = Y k * Z
    rw [hZY k e hZk]
    simp only [Y, Matrix.add_mul, Matrix.mul_assoc, hZH', Matrix.mul_neg,
      ← Matrix.mul_assoc (E k) Z, hEk, Matrix.smul_mul, Matrix.mul_smul, smul_sub, Matrix.mul_assoc]
    abel
  have hZframe : Z = (ct : ℂ) • D - (st : ℂ) • T := by
    have hh : (ct : ℂ) * ct + (st : ℂ) * st = 1 := by exact_mod_cast (show ct * ct + st * st = 1 by simpa [pow_two] using hct)
    change Z = (ct : ℂ) • ((ct : ℂ) • Z + (st : ℂ) • H) -
      (st : ℂ) • ((-(st : ℂ)) • Z + (ct : ℂ) • H)
    nth_rw 1 [← one_smul ℂ Z, ← hh]
    module
  have hRelative (k : Fin 4) (e : ℂ) (he : e * e = 1)
      (hZk : Z * E k = e • E k) (hEk : E k * Z = e • E k) :
      X k = (1 / 2 : ℂ) • ((1 + e • N) * Y k) ∧ Commute D (Y k) ∧ Commute N (Y k) := by
    have hYY := hYZ k e hZk hEk
    have hDY : Commute D (Y k) := ((hYY.smul_left (ct : ℂ)).add_left ((hYH k).smul_left (st : ℂ)))
    have hTY : Commute T (Y k) := ((hYY.smul_left (-(st : ℂ))).add_left ((hYH k).smul_left (ct : ℂ)))
    have hE : E k = (1 / 2 : ℂ) • ((1 + e • Z) * Y k) := by
      simp only [Matrix.add_mul, one_mul, Matrix.smul_mul, hZY k e hZk, smul_smul, he, one_smul, Y]
      module
    refine ⟨?_, hDY, (hDY.smul_left _).sub_left (hTY.smul_left _)⟩
    have hpqC : (p : ℂ) + q = 1 := by exact_mod_cast hpq
    have hrsC : (r : ℂ) + s = 1 := by exact_mod_cast hrs
    simpa only [X, N, Complex.ofReal_mul, Complex.ofReal_sub] using
      pauli_population_entry D T Z (Y k) (E k) hDsq hTsq hDT hDY hTY ct st p q r s hpqC hrsC hZframe e hE
  have hEig (k : Fin 4) (e : ℂ) (hk : Z k k = e) :
      Z * E k = e • E k ∧ E k * Z = e • E k := by
    let v : Fin 4 → ℂ := ![1, 1, -1, -1]
    have hke : v k = e := by simpa only [Z, weightedSignedC4Zbip, Matrix.diagonal_apply_eq, v] using hk
    constructor <;> ext i j
    · change (Matrix.diagonal v * E k) i j = _
      rw [Matrix.diagonal_mul]
      by_cases hi : k = i
      · subst i
        rw [hke]
        rfl
      · simp [E, hi]
    · change (E k * Matrix.diagonal v) i j = _
      rw [Matrix.mul_diagonal]
      by_cases hj : k = j
      · subst j
        rw [hke]
        exact mul_comm _ _
      · simp [E, hj]
  have he0 := hEig 0 1 (by rw [show Z = weightedSignedC4Zbip from rfl, weightedSignedC4Zbip, Matrix.diagonal_apply_eq]; rfl)
  have he2 := hEig 2 (-1) (by rw [show Z = weightedSignedC4Zbip from rfl, weightedSignedC4Zbip, Matrix.diagonal_apply_eq]; rfl)
  obtain ⟨hX0, hYD0, hYN0⟩ := hRelative 0 1 (by norm_num)
    (by simpa only [one_smul] using he0.1) (by simpa only [one_smul] using he0.2)
  obtain ⟨hX2, hYD2, hYN2⟩ := hRelative 2 (-1) (by norm_num)
    (by simpa only [neg_one_smul] using he2.1) (by simpa only [neg_one_smul] using he2.2)
  let f : ℝ := ((p - q) * ct)^2 + ((p - q) * (r - s) * st)^2
  have hf : f < 1 := by
    have hrsBound : (r - s)^2 ≤ 1 := by nlinarith [mul_nonneg hr hs, congrArg (· ^ 2) hrs]
    have hpsq : (p - q)^2 < 1 := by nlinarith [mul_pos hp hq, congrArg (· ^ 2) hpq]
    have hBound := mul_le_mul_of_nonneg_right hrsBound (sq_nonneg ((p - q) * st))
    dsimp only [f]
    nlinarith [hBound, congrArg (fun z : ℝ => (p-q)^2 * z) hct]
  have hN : N * N = (f : ℂ) • 1 := by
    simp only [N, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_smul, Matrix.smul_mul, smul_sub,
      smul_smul, hDsq, hTsq]
    rw [hDT]
    simp only [smul_neg]
    dsimp only [f]
    push_cast
    module
  let κ : ℂ := (1 - (f : ℂ)) / 4
  have hne : (1 : ℂ) ≠ (f : ℂ) := by exact_mod_cast hf.ne'
  have hκ : κ ≠ 0 := div_ne_zero (sub_ne_zero.mpr hne) (by norm_num)
  have hX : matBracket (X 0) (X 2) = κ • matBracket (Y 0) (Y 2) := by
    have hBlocks : (1 + N) * (1 - N) = (1 - (f : ℂ)) • (1 : CMatrix (Fin 4) (Fin 4)) := by
      simp only [Matrix.mul_sub, Matrix.add_mul, mul_one, one_mul, hN, sub_smul, one_smul]
      abel
    have hBlocks' : (1 - N) * (1 + N) = (1 - (f : ℂ)) • (1 : CMatrix (Fin 4) (Fin 4)) := by
      simp only [Matrix.sub_mul, Matrix.mul_add, mul_one, one_mul, hN, sub_smul, one_smul]
      abel
    have move (A J B K : CMatrix (Fin 4) (Fin 4)) (h : Commute J B) :
        (A * J) * (B * K) = (A * B) * (J * K) := by
      simp only [Matrix.mul_assoc, ← Matrix.mul_assoc J B, h.eq]
    simp only [matBracket, hX0, hX2, one_smul, neg_one_smul, ← sub_eq_add_neg,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      move _ _ _ _ ((Commute.one_right _).sub_right hYN0.symm),
      move _ _ _ _ ((Commute.one_right _).add_right hYN2.symm), hBlocks, hBlocks',
      Matrix.smul_mul, one_mul, ← smul_sub, κ]
    module
  have hYNe : matBracket (Y 0) (Y 2) ≠ 0 := by
    intro he
    have hh := congrFun (congrFun he (0 : Fin 4)) (1 : Fin 4)
    simp [matBracket, Y, E, H, weightedSignedC4H, Matrix.mul_apply, Fin.sum_univ_four,
      Matrix.single_apply, Complex.ofReal_ne_zero.mpr hcsNe, Complex.ofReal_ne_zero.mpr hsnNe] at hh
  have hBracketComm : Commute (matBracket (X 0) (X 2)) D := by
    rw [hX]
    exact ((hYD0.symm.mul_left hYD2.symm).sub_left (hYD2.symm.mul_left hYD0.symm)).smul_left _
  let G := Matrix.diagonal d + γ • H
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hBridge : G = Vᴴ * D * V := by
    change G = Vᴴ * tiltedGt cs sn ct st * V
    rw [← hAxis]
    change G = Vᴴ * (V * G * Vᴴ) * V
    have hx (A : CMatrix (Fin 4) (Fin 4)) : Vᴴ * (V * A) = A := by
      rw [← Matrix.mul_assoc, hV, one_mul]
    simp only [Matrix.mul_assoc, hx, hV, mul_one]
  have hMul (A B : CMatrix (Fin 4) (Fin 4)) :
      (Vᴴ * A * V) * (Vᴴ * B * V) = Vᴴ * (A * B) * V := matrix_conj_mul V A B hVr
  have hBracket :
      matBracket (Vᴴ * X 0 * V) (Vᴴ * X 2 * V) = Vᴴ * matBracket (X 0) (X 2) * V := by
    simp only [matBracket, hMul, Matrix.mul_sub, Matrix.sub_mul]
  have hComm : Commute (matBracket (Vᴴ * X 0 * V) (Vᴴ * X 2 * V)) G := by
    show matBracket (Vᴴ * X 0 * V) (Vᴴ * X 2 * V) * G =
      G * matBracket (Vᴴ * X 0 * V) (Vᴴ * X 2 * V)
    rw [hBracket]
    conv_lhs => rw [hBridge, hMul]
    conv_rhs => rw [hBridge, hMul]
    exact congrArg (fun J : CMatrix (Fin 4) (Fin 4) => Vᴴ * J * V) hBracketComm.eq
  have hZero := shadow_bracket_eq_zero_of_commute H Z hHsq hZsq hZH hZd
    _ _ (hPop 0) (hPop 2) d γ hγ hComm
  rw [hBracket] at hZero
  have hZero' := congrArg (fun J : CMatrix (Fin 4) (Fin 4) => V * J * Vᴴ) hZero
  have hFinal : matBracket (X 0) (X 2) = 0 := by
    simpa only [Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_assoc, ← Matrix.mul_assoc V Vᴴ,
      hVr, one_mul, mul_one] using hZero'
  rw [hX] at hFinal
  apply hYNe
  apply smul_right_injective (CMatrix (Fin 4) (Fin 4)) hκ
  simpa only [smul_zero] using hFinal

open HeadlineShadowGQuantumB2ConnectedGe3
  (weightedSignedC4_involution_dichotomy tiltedGtPerp_herm weightedSignedC4H_diag_zero)
open HeadlineShadowGQuantumB2FourVertexClose (weightedSignedC4_tilted_anticommutant_in_L_all)
open private active_beta_has_normalized_blocks antipodal_beta_normalized_first_column
  popRowProjector popRowProjector_smul popRow
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalClose

private theorem signedC4_axes_of_antipodal_cross
    (cs sn : ℝ) (hc : cs ^ 2 + sn ^ 2 = 1) (hcs : cs ≠ 0) (hsn : sn ≠ 0)
    (D R : CMatrix (Fin 4) (Fin 4)) (hDh : D.IsHermitian) (hDs : D * D = 1)
    (hR : Rᴴ * R = 1) (hAnti : D * R + R * D = 0)
    (hDL : InStrictB2L (weightedSignedC4H cs sn) D)
    (hRL : InStrictB2L (weightedSignedC4H cs sn) R) :
    ∃ (ct st : ℝ) (z : ℂ), ct ^ 2 + st ^ 2 = 1 ∧ star z * z = 1 ∧
      D = tiltedGt cs sn ct st ∧ R = z • tiltedGtPerp cs sn ct st := by
  have hTilt : ∃ ct st : ℝ, ct ^ 2 + st ^ 2 = 1 ∧ D = tiltedGt cs sn ct st := by
    rcases weightedSignedC4_involution_dichotomy cs sn hc hcs hsn D hDL hDh hDs with
      ⟨δ, hδ, hD⟩ | ⟨ct, st, ht, _, hD⟩
    · obtain ⟨f, z, hF⟩ := hRL
      have hMatrix := hAnti
      rw [hD, hF] at hMatrix
      have hDNonzero (i : Fin 4) : (δ i : ℂ) ≠ 0 := by rcases hδ i with h | h <;> simp [h]
      have hf (i : Fin 4) : f i = 0 := by
        have hh := congrFun (congrFun hMatrix i) i
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.diagonal_apply_eq,
          Matrix.smul_apply, smul_eq_mul, weightedSignedC4H_diag_zero, mul_zero, add_zero,
          Matrix.zero_apply] at hh
        exact (mul_eq_zero.mp (show (2 * (δ i : ℂ)) * f i = 0 from by linear_combination hh)).resolve_left
          (mul_ne_zero (by norm_num) (hDNonzero i))
      have hz : z ≠ 0 := by
        intro hz
        rw [show f = 0 from funext hf, hz, Matrix.diagonal_zero', zero_smul, add_zero] at hF
        rw [hF, mul_zero] at hR
        exact zero_ne_one hR
      have hEdge (i j : Fin 4) (hij : i ≠ j) (hij' : weightedSignedC4H cs sn i j ≠ 0) :
          δ i = -δ j := by
        have hh := congrFun (congrFun hMatrix i) j
        simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
          Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul, zero_add, Matrix.zero_apply] at hh
        have hz' : ((δ i : ℂ) + (δ j : ℂ)) * (z * weightedSignedC4H cs sn i j) = 0 := by
          linear_combination hh
        have hp := (mul_eq_zero.mp hz').resolve_right (mul_ne_zero hz hij')
        exact eq_neg_of_add_eq_zero_left (by exact_mod_cast hp)
      have h02 := hEdge 0 2 (by decide) (by simpa [weightedSignedC4H] using hcs)
      have h03 := hEdge 0 3 (by decide) (by simpa [weightedSignedC4H] using hsn)
      have h12 := hEdge 1 2 (by decide) (by simpa [weightedSignedC4H] using hsn)
      refine ⟨δ 0, 0, ?_, ?_⟩
      · rcases hδ 0 with hg | hg <;> norm_num [hg]
      · have hδfun : (fun i : Fin 4 => (δ i : ℂ)) =
            fun i => (δ 0 : ℂ) * (![1, 1, -1, -1] : Fin 4 → ℂ) i := by
          funext i
          have h1 : δ 1 = δ 0 := h12.trans h02.symm
          have h2 : δ 2 = -δ 0 := by linarith [h02]
          have h3 : δ 3 = -δ 0 := by linarith [h03]
          fin_cases i
          · change (δ 0 : ℂ) = (δ 0 : ℂ) * 1
            rw [mul_one]
          · change (δ 1 : ℂ) = (δ 0 : ℂ) * 1
            rw [h1, mul_one]
          · change (δ 2 : ℂ) = (δ 0 : ℂ) * (-1)
            simp [h2]
          · change (δ 3 : ℂ) = (δ 0 : ℂ) * (-1)
            simp [h3]
        rw [hD, hδfun, tiltedGt]
        simp only [Complex.ofReal_zero, zero_smul, add_zero, weightedSignedC4Zbip,
          ← Matrix.diagonal_smul]
        rfl
    · exact ⟨ct, st, ht, hD⟩
  obtain ⟨ct, st, hct, hD⟩ := hTilt
  have hSwap : R * tiltedGt cs sn ct st + tiltedGt cs sn ct st * R = 0 := by
    rw [← hD, add_comm, hAnti]
  obtain ⟨z, hz⟩ :=
    weightedSignedC4_tilted_anticommutant_in_L_all cs sn ct st hc hcs hsn hct R hRL hSwap
  have hu : (star z * z) • (1 : CMatrix (Fin 4) (Fin 4)) = 1 := by
    rw [hz, Matrix.conjTranspose_smul, (tiltedGtPerp_herm cs sn ct st).eq, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, tiltedGtPerp_sq cs sn ct st hc hct] at hR
    exact hR
  refine ⟨ct, st, z, hct, ?_, hD, hz⟩
  simpa using congrFun (congrFun hu (0 : Fin 4)) (0 : Fin 4)

private theorem popRowProjector_eq_single_conjugation
    {M : Type*} [Fintype M] [DecidableEq M] (A : CMatrix M M) (k : M) :
    popRowProjector A k = Aᴴ * Matrix.single k k (1 : ℂ) * A := by
  ext i j
  have hSingle (i t : M) : (Aᴴ * Matrix.single k k (1 : ℂ)) i t =
      if t = k then star (A k i) else 0 := by
    rw [Matrix.mul_apply, Finset.sum_eq_single k]
    · by_cases ht : t = k
      · subst t
        simp [Matrix.conjTranspose_apply]
      · simp [Ne.symm ht, ht]
    · intro m _ hm
      simp [Ne.symm hm]
    · simp
  simp only [popRowProjector, popRow, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, star_star]
  rw [Matrix.mul_apply, Finset.sum_eq_single k]
  · simp [hSingle]
  · intro t _ ht
    simp [hSingle, ht]
  · simp

omit [Nonempty B] in
private theorem toCanon_one_and_single
    (H : CMatrix (Qubit × B) (Qubit × B)) (C : WeightedSignedC4Gauge (Qubit × B) H) :
    C.toCanon (1 : CMatrix (Qubit × B) (Qubit × B)) = 1 ∧
      ∀ k : Fin 4, C.toCanon (Matrix.single (C.e k) (C.e k) (1 : ℂ)) = Matrix.single k k 1 := by
  constructor
  · unfold WeightedSignedC4Gauge.toCanon
    rw [Matrix.submatrix_one_equiv, Matrix.mul_one, C.diag_unitary_left]
  · intro k
    ext i j
    rw [C.toCanon_apply]
    by_cases hi : i = k <;> by_cases hj : j = k
    · subst i; subst j
      simpa [Matrix.single_apply, mul_comm] using C.hφ k
    · simp [Ne.symm hj]
    · simp [Ne.symm hi]
    · simp [Ne.symm hi]

/-- Antipodal beta sector flips on a weighted signed four-cycle are
impossible if the transported axis is in the shadow. This uses the
population commutator, including when both matter marginals are balanced. -/
theorem ctx_weightedSignedC4_antipodal_beta_flip_false_of_shadow_transport
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hGh : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGs : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) (hpq : p + q = 1)
    (hMarg : ∀ i j : Qubit, matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p : ℂ) else (q : ℂ)) else 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0)
    (hFlip : F.W * (Matrix.diagonal d + γ • H) * F.Wᴴ = -(Matrix.diagonal d + γ • H))
    (hAxis : InStrictB2L H (F.V0 * (Matrix.diagonal d + γ • H) * F.V0ᴴ))
    (hRow : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ)) :
    False := by
  let G := Matrix.diagonal d + γ • H
  let D := F.V0 * G * F.V0ᴴ
  obtain ⟨r, s, V, U, Q, hr, hs, hrs, hV, hU, hQ, hA, hB, hC, hE⟩ :=
    active_beta_has_normalized_blocks G hGh hGs g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
      F hIP hBeta
  obtain ⟨z, hz, hUz⟩ := antipodal_beta_normalized_first_column G hGh hGs (C.e 0) g F hIP hBeta hAnti
    r s hr hs V U hV hU hA hC
  have hVr : V * Vᴴ = 1 := mul_eq_one_comm.mp hV
  have hD : V * G * Vᴴ = D := by
    have hCyc (X : CMatrix (Qubit × B) (Qubit × B)) :
        D * (F.V0 * X) = F.V0 * (G * X) := by
      have hx : F.V0ᴴ * (F.V0 * X) = X := by rw [← Matrix.mul_assoc, F.hV0_l, one_mul]
      simp only [D, Matrix.mul_assoc, hx]
    have hP (t : Qubit) : Commute G (invSectorP G t) := by
      show G * invSectorP G t = invSectorP G t * G
      fin_cases t <;>
        simp [invSectorP, Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, add_comm]
    have hAT : D * gBlk g 0 0 = gBlk g 0 0 * G := by
      change D * gBlk g 0 0 = gBlk g 0 0 * G
      rw [F.hBlk0 0]
      let X := F.u0p 0 • (F.V0 * invSectorP G 0) + F.u0m 0 • (F.V0 * invSectorP G 1)
      change D * X = X * G
      dsimp only [X]
      simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hCyc,
        (hP 0).eq, (hP 1).eq, Matrix.mul_assoc]
    rw [hA, Matrix.mul_smul, Matrix.smul_mul] at hAT
    have hAV := smul_right_injective (CMatrix (Qubit × B) (Qubit × B))
      (Complex.ofReal_ne_zero.mpr hr.ne') hAT
    rw [← hAV, Matrix.mul_assoc, hVr, mul_one]
  let R := V * Q * Vᴴ
  have hQR : Rᴴ * R = 1 := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V, hV, one_mul,
      ← Matrix.mul_assoc Qᴴ Q, hQ, hVr]
  let x := (r : ℂ) * (s : ℂ)
  have hx : x ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Complex.ofReal_ne_zero.mpr hs.ne')
  have hR : gBlk g 0 0 * (gBlk g 0 1)ᴴ = x • R := by
    rw [hA, hB]
    simp only [R, x, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul]
    simp [mul_comm, Matrix.mul_assoc]
  have hRA : D * R + R * D = 0 := by
    have he := active_row_cross_anticomm_of_sector_flip G hGh g F hFlip 0
    change D * (gBlk g 0 0 * (gBlk g 0 1)ᴴ) + (gBlk g 0 0 * (gBlk g 0 1)ᴴ) * D = 0 at he
    rw [hR, Matrix.mul_smul, Matrix.smul_mul, ← smul_add] at he
    exact smul_right_injective (CMatrix _ _) hx (by simpa only [smul_zero] using he)
  have hRL : InStrictB2L H R := by
    rw [hR] at hRow
    have he := inStrictB2L_smul x⁻¹ hRow
    rwa [smul_smul, inv_mul_cancel₀ hx, one_smul] at he
  obtain ⟨hOne, hSingle⟩ := toCanon_one_and_single H C
  let Vc := C.toCanon V
  let Dc := C.toCanon D
  let Rc := C.toCanon R
  have hV' : Vcᴴ * Vc = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, hV, hOne]
  have hGAdj : Gᴴ = G := hGh.eq
  have hD' : Dc.IsHermitian ∧ Dc * Dc = 1 := by
    have hDh : Dᴴ = D := by
      rw [← hD]; simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hGAdj, Matrix.mul_assoc]
    have hDs : D * D = 1 := by
      rw [← hD]
      have h' := matrix_conj_mul Vᴴ G G (by simpa only [Matrix.conjTranspose_conjTranspose] using hV)
      have hGsq : G * G = 1 := hGs
      simpa only [Matrix.conjTranspose_conjTranspose, hGsq, Matrix.mul_one, hVr] using h'
    exact ⟨by show Dcᴴ = Dc; rw [← C.toCanon_conjTranspose, hDh],
      by rw [← C.toCanon_mul, hDs, hOne]⟩
  have hR' : Rcᴴ * Rc = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, hQR, hOne]
  have hRA' : Dc * Rc + Rc * Dc = 0 := by
    have he := congrArg C.toCanon hRA
    have hZero : C.toCanon (0 : CMatrix (Qubit × B) (Qubit × B)) = 0 := by
      simp [WeightedSignedC4Gauge.toCanon]
    simpa only [Dc, Rc, C.toCanon_add, C.toCanon_mul, hZero] using he
  obtain ⟨ct, st, t, hct, ht, hDc, hRc⟩ := signedC4_axes_of_antipodal_cross C.cs C.sn
    C.hcs C.hcs_ne C.hsn_ne Dc Rc hD'.1 hD'.2 hR' hRA'
    ((C.inStrictB2L_iff _).mp hAxis) ((C.inStrictB2L_iff _).mp hRL)
  let T := tiltedGtPerp C.cs C.sn ct st
  let dc : Fin 4 → ℂ := d ∘ C.e
  let γc := γ * (C.α : ℂ)
  have hγc : γc ≠ 0 := mul_ne_zero hγ (Complex.ofReal_ne_zero.mpr C.hα)
  have hDiagCanon : C.toCanon (Matrix.diagonal d) = Matrix.diagonal dc := by
    ext i j
    rw [C.toCanon_apply]
    by_cases hij : i = j
    · subst j
      have hp := C.hφ i
      simp only [Matrix.diagonal_apply_eq, dc, Function.comp_apply]
      linear_combination d (C.e i) * hp
    · simp [dc, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (C.e.injective.ne hij)]
  have hGc : C.toCanon G = Matrix.diagonal dc + γc • weightedSignedC4H C.cs C.sn := by
    have hp : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
    rw [show G = Matrix.diagonal d + γ • H from rfl, C.toCanon_add, C.toCanon_smul,
      hDiagCanon, hp, smul_smul]
  have hCanTransport :
      Vc * (Matrix.diagonal dc + γc • weightedSignedC4H C.cs C.sn) * Vcᴴ =
        tiltedGt C.cs C.sn ct st := by
    rw [← hGc, ← hDc]
    change C.toCanon V * C.toCanon G * (C.toCanon V)ᴴ = C.toCanon D
    rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, ← C.toCanon_mul, hD]
  apply signedC4_pop_shadow_bracket_obstruction C.cs C.sn ct st C.hcs C.hcs_ne C.hsn_ne hct
    p q (r * r) (s * s) hp hq hpq (mul_self_nonneg _) (mul_self_nonneg _) hrs dc γc hγc Vc hV'
    hCanTransport
  intro k
  let P (k : Qubit × B) := compressedEffect ctx.ω.matrix (localLiftA g) k
  obtain ⟨hPop, δ, κ, hL⟩ :=
    localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p q hMarg g hg (C.e k)
  have hAm : V * G = D * V := by rw [← hD, Matrix.mul_assoc, hV, mul_one]
  have hBV : V * Qᴴ = Rᴴ * V := by
    simp only [R, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc, hV, mul_one]
  have hBlocks :
      gBlk g 0 0 = (r : ℂ) • V ∧
      gBlk g 1 0 = ((s : ℂ) * z) • (D * V) ∧
      gBlk g 0 1 = (s : ℂ) • (Rᴴ * V) ∧
      gBlk g 1 1 = (-(r : ℂ) * z) • (D * Rᴴ * V) := by
    refine ⟨hA, ?_, ?_, ?_⟩
    · rw [hC, hUz, Matrix.mul_smul, smul_smul, hAm]
    · rw [hB, hBV]
    · have hInner : V * G * Qᴴ = D * Rᴴ * V := by
        rw [hAm, Matrix.mul_assoc, hBV, ← Matrix.mul_assoc]
      rw [hE, hUz, Matrix.mul_smul, Matrix.smul_mul, smul_smul, hInner]
  have hPop' : C.toCanon (P (C.e k)) =
      Vcᴴ * (((p * (r * r) : ℝ) : ℂ) • Matrix.single k k 1 +
        ((p * (s * s) : ℝ) : ℂ) • (Dc * Matrix.single k k 1 * Dc) +
        ((q * (s * s) : ℝ) : ℂ) • (T * Matrix.single k k 1 * T) +
        ((q * (r * r) : ℝ) : ℂ) • (T * Dc * Matrix.single k k 1 * Dc * T)) * Vc := by
    change P (C.e k) = _ at hPop
    rw [hPop]
    change C.toCanon ((p : ℂ) • (popRowProjector (gBlk g 0 0) (C.e k) +
      popRowProjector (gBlk g 1 0) (C.e k)) +
      (q : ℂ) • (popRowProjector (gBlk g 0 1) (C.e k) +
      popRowProjector (gBlk g 1 1) (C.e k))) = _
    obtain ⟨hb00, hb10, hb01, hb11⟩ := hBlocks
    rw [hb00, hb10, hb01, hb11]
    have hrC : star (r : ℂ) * (r : ℂ) = ((r * r : ℝ) : ℂ) := by simp
    have hsC : star (s : ℂ) * (s : ℂ) = ((s * s : ℝ) : ℂ) := by simp
    have hsz : star ((s : ℂ) * z) * ((s : ℂ) * z) = ((s * s : ℝ) : ℂ) := by
      rw [star_mul', show (star (s : ℂ) * star z) * ((s : ℂ) * z) =
        (star (s : ℂ) * s) * (star z * z) by ring, hz, mul_one, hsC]
    have hrz : star (-(r : ℂ) * z) * (-(r : ℂ) * z) = ((r * r : ℝ) : ℂ) := by
      rw [star_mul', show (star (-(r : ℂ)) * star z) * (-(r : ℂ) * z) =
        (star (r : ℂ) * r) * (star z * z) by rw [star_neg]; ring, hz, mul_one, hrC]
    have hVc : C.toCanon V = Vc := rfl
    have hDcan : C.toCanon D = Dc := rfl
    have hRcan : C.toCanon R = t • T := hRc
    have hTadj : Tᴴ = T := (tiltedGtPerp_herm C.cs C.sn ct st).eq
    simp only [popRowProjector_smul, hrC, hsC, hsz, hrz]
    simp only [popRowProjector_eq_single_conjugation,
      C.toCanon_add, C.toCanon_smul, C.toCanon_mul, C.toCanon_conjTranspose, hSingle,
      hVc, hDcan, hRcan, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hD'.1.eq, Matrix.conjTranspose_smul, hTadj, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Complex.ofReal_mul]
    match_scalars <;> (first
      | linear_combination ((q : ℂ) * (s : ℂ)^2) * ht
      | linear_combination ((q : ℂ) * (r : ℂ)^2) * ht
      | ring)
  have hReturn := (C.inStrictB2L_iff _).mp
    (show InStrictB2L H (P (C.e k)) from ⟨fun i => (δ i : ℂ), (κ : ℂ), hL⟩)
  rw [hPop', hDc] at hReturn
  exact hReturn

open HeadlineShadowGQuantumB2ShiftedAndR2Close (nonbipartite_shifted_twoSite_beta_V0_in_L)

/-- Two active sector-flipping partners on the same weighted signed-four-cycle
axis are incompatible when the first gate is beta. All relative phases and
positive marginal weights are covered. -/
theorem ctx_weightedSignedC4_beta_false_of_two_sector_flips
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hSq : H * H = 1) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hGh : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGs : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0,0) * w (1,1) - w (0,1) * w (1,0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (L : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hIL : ‖vecIP L.u0p L.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hFlip : F.W * (Matrix.diagonal d + γ • H) * F.Wᴴ = -(Matrix.diagonal d + γ • H))
    (hFlipL : L.Wᴴ * (Matrix.diagonal d + γ • H) * L.W = -(Matrix.diagonal d + γ • H)) :
    False := by
  let G := Matrix.diagonal d + γ • H
  have hNe : H ≠ 0 := by
    intro he
    have hzero := congrFun (congrFun hSq (C.e 0)) (C.e 0)
    simp [he] at hzero
  let B₀ : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (w (0,i) : ℂ))
  let B₁ : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (w (1,i) : ℂ))
  have hIndep (z t : ℂ) (he : z • B₀ + t • B₁ = 0) : z = 0 ∧ t = 0 := by
    have he₀ : z * (w (0,0) : ℂ) + t * (w (1,0) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 0) 0
    have he₁ : z * (w (0,1) : ℂ) + t * (w (1,1) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 1) 1
    have hne : (w (0,0) : ℂ) * w (1,1) - (w (0,1) : ℂ) * w (1,0) ≠ 0 := by exact_mod_cast hDet
    constructor
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (1,1) : ℂ) * he₀ - (w (1,0) : ℂ) * he₁
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (0,0) : ℂ) * he₁ - (w (0,1) : ℂ) * he₀
  have hType (i j k l : Qubit) : ctx.ω.matrix (i,j) (k,l) =
      if i = k then (if i = 0 then B₀ j l else B₁ j l) else 0 := by
    rw [hω]
    fin_cases i <;> fin_cases k <;> simp [B₀, B₁, Matrix.diagonal_apply, Prod.mk.injEq]
  let p (i : Qubit) := w (i,0) + w (i,1)
  have hp (i : Qubit) : 0 < p i := by
    by_contra! hn
    have h0 : w (i,0) = 0 := by dsimp only [p] at hn; linarith [hw (i,0), hw (i,1)]
    have h1 : w (i,1) = 0 := by dsimp only [p] at hn; linarith [hw (i,0), hw (i,1)]
    fin_cases i
    · exact hDet (by change w (0,0) = 0 at h0; change w (0,1) = 0 at h1; simp [h0, h1])
    · exact hDet (by change w (1,0) = 0 at h0; change w (1,1) = 0 at h1; simp [h0, h1])
  have hpSum : p 0 + p 1 = 1 := by
    have he := ctx.ω.trace_one
    rw [hω] at he
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two] at he
    exact_mod_cast he
  have hMarg (i j : Qubit) : matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p 0 : ℂ) else (p 1 : ℂ)) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [matterMarginalA, hω, Fin.sum_univ_two, p, Prod.mk.injEq]
  have hD : InStrictB2L H (F.V0 * G * F.V0ᴴ) := by
    refine nonbipartite_shifted_twoSite_beta_V0_in_L ctx H hDiag hNe hKern w hω B₀ B₁
      hIndep hType (p 0) (p 1) hpSum hMarg G hGh hGs g h hg hh F hBeta (-1) (Or.inr rfl)
      ?_ L hIL (-1) (Or.inr rfl) ?_ ?_
    · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hFlip
    · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hFlipL
    · right
      dsimp only [p] at hpSum
      linarith
  have hRow (r : Qubit) : InStrictB2L H (gBlk g r 0 * (gBlk g r 1)ᴴ) := by
    obtain ⟨hr0, hr1⟩ :=
      localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B₀ B₁ hIndep hType g hg 1 0
    fin_cases r
    · exact hr0
    · exact hr1
  by_cases hAnti : F.u0p 0 * F.u0m 1 + F.u0p 1 * F.u0m 0 = 0
  · exact ctx_weightedSignedC4_antipodal_beta_flip_false_of_shadow_transport ctx H hH hDiag hNe C d γ hγ
      hGh hGs hKern (p 0) (p 1) (hp 0) (hp 1) hpSum hMarg g hg F hIP hBeta
      hAnti hFlip hD (hRow 0)
  · exact HeadlineShadowGQuantumB2Ge3Closure.beta_sector_flip_nonantipodal_shadow_transport_false
      H hDiag hConn hSq G hGh hGs g F hIP hAnti hFlip hD hRow

/-- Invertible probes for the admitted gates of a both-passive site give
PPT for arbitrary interleavings. This criterion allows distinct mediator
transport in the two input columns of every gate. -/
theorem ctx_diagonal_ppt_of_both_passive_invertible_twoSite_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ rh sh : Qubit,
        let W := localLiftB h * localLiftA g
        IsUnit ((partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
          (fun r => (r,rh)) (fun s => (s,sh))))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
      (q r s : Qubit) : ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
      obtain ⟨h, hh, rh, sh, hProbe⟩ := hProbes g hg
      exact ctx_passive_column_grams_scalar_of_invertible_twoSite_probe ctx H hH hDiag hConn a b c
        hab hbc hca hKern w hω g h hg hh (hPass g hg) rh sh hProbe q r s
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρM hρM
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨x, hx⟩ := hGram g hg 0 0 0
  obtain ⟨y, hy⟩ := hGram g hg 0 0 1
  obtain ⟨z, hz⟩ := hGram gᴴ hAdj 0 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact ⟨x, y, z, hx, hy, hz⟩

theorem ctx_diagonal_not_gie_of_both_passive_invertible_twoSite_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ rh sh : Qubit,
        let W := localLiftB h * localLiftA g
        IsUnit ((partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
          (fun r => (r,rh)) (fun s => (s,sh))))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_diagonal_ppt_of_both_passive_invertible_twoSite_probes ctx H hH hDiag hConn
    a b c hab hbc hca hKern w hw hω hPass hProbes word hMem ρM.matrix ρM.positive

/-- An off-diagonal response confined to one transported input column of a
both-passive gate forces scalar Grams in that column. The probes themselves
have rank one on shadow edges, and the support graph can be bipartite. -/
theorem ctx_passive_column_grams_scalar_of_isolated_twoSite_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hV : ∀ t, (V t)ᴴ * V t = 1)
    (hNorm : ∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1)
    (hBlk : ∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r))
    (q rh sh : Qubit)
    (hProbe :
      let K (t : Qubit) := (V t)ᴴ *
        (∑ j : Qubit, (w (t,j) : ℂ) • ((gBlk h sh j)ᴴ * gBlk h rh j)) * V t
      K q a b ≠ 0 ∧ ∀ t, t ≠ q → ∀ i j, H i j ≠ 0 → K t i j = 0) :
    ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let M := Qubit × B
  let W := localLiftB h * localLiftA g
  let E (i j : M) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rh)) (fun s => (s,sh))
  let K (t : Qubit) := (V t)ᴴ *
    (∑ j : Qubit, (w (t,j) : ℂ) • ((gBlk h sh j)ᴴ * gBlk h rh j)) * V t
  change K q a b ≠ 0 ∧ ∀ t, t ≠ q → ∀ i j, H i j ≠ 0 → K t i j = 0 at hProbe
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
  have hEq (i j : M) (hij : H i j ≠ 0) (k l : M) (hkl : H k l ≠ 0)
      (r s : Qubit) :
      H k l * E i j r s = H i j * E k l r s :=
    ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j k l
      (fun he => hij (he ▸ hDiag j)) (fun he => hkl (he ▸ hDiag l)) (r,rh) (s,sh)
  have hRank (i j : M) (hij : H i j ≠ 0) (r s : Qubit) :
      E i j r s = u q j r * K q i j * star (u q i s) := by
    have he := passive_edge_probe_factorization w g h V u hBlk rh sh i j
    dsimp only at he
    have he' := congrFun (congrFun he r) s
    change (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun t => (t,rh)) (fun t => (t,sh)) r s = _
    rw [hω]
    simp only [Matrix.submatrix_apply] at he' ⊢
    rw [he']
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · intro t _ ht
      change u t j r * K t i j * star (u t i s) = 0
      rw [hProbe.2 t ht i j hij, mul_zero, zero_mul]
    · simp
  have hVec (i : M) : ∃ r, u q i r ≠ 0 := by
    by_contra! he
    simpa [he] using hNorm q i
  obtain ⟨r₀, hr₀⟩ := hVec b
  obtain ⟨s₀, hs₀⟩ := hVec a
  have hRef : E a b r₀ s₀ ≠ 0 := by
    rw [hRank a b hab]
    exact mul_ne_zero (mul_ne_zero hr₀ hProbe.1) (star_ne_zero.mpr hs₀)
  have hKne (i j : M) (hij : H i j ≠ 0) : K q i j ≠ 0 := by
    intro hk
    have he := hEq i j hij a b hab r₀ s₀
    rw [hRank i j hij, hk, mul_zero, zero_mul, mul_zero] at he
    exact (mul_ne_zero hij hRef) he.symm
  intro r s
  let P (i : M) : ℂ := star (u q i r) * u q i s
  have hEdge (i j : M) (hij : H i j ≠ 0) : P i = P j := by
    have hij' : graphAdj H i j := ⟨fun he => hij (he ▸ hDiag j), hij⟩
    have hji : H j i ≠ 0 := (graphAdj_symm H hH hij').2
    obtain ⟨t, ht⟩ := hVec j
    apply unit_scaled_vec_projectors (u q i) (u q j)
      (H i j * K q j i * star (u q j t))
      (H j i * K q i j * star (u q i t))
      (mul_ne_zero (mul_ne_zero hij (hKne j i hji)) (star_ne_zero.mpr ht))
      (hNorm q i) (hNorm q j) _ r s
    intro k
    have he := hEq j i hji i j hij k t
    rw [hRank j i hji, hRank i j hij] at he
    linear_combination he
  have hConst (i : M) : P a = P i := by
    induction hConn a i with
    | refl => rfl
    | @tail j k _ he ih => exact ih.trans (hEdge j k he.2)
  refine ⟨P a, ?_⟩
  rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V q)ᴴ (V q), hV q, one_mul,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      mul_one, Pi.mul_apply, Pi.star_apply] using (hConst i).symm
  · simp [he]


/-- Isolated first-column responses for the admitted site-A gates suffice
for arbitrary-word PPT on diagonal matter. The witnesses may vary with
the gate, including when the proof tests its adjoint. -/
theorem ctx_diagonal_ppt_of_passive_siteA_isolated_twoSite_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        localLiftB h ∈ ctx.G ∧
        ∃ (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
          (u : Qubit → (Qubit × B) → Qubit → ℂ) (rh sh : Qubit),
          (∀ t, (V t)ᴴ * V t = 1) ∧ (∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1) ∧
          (∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r)) ∧
          let K (t : Qubit) := (V t)ᴴ *
            (∑ j : Qubit, (w (t,j) : ℂ) • ((gBlk h sh j)ᴴ * gBlk h rh j)) * V t
          K 0 a b ≠ 0 ∧ ∀ i j, H i j ≠ 0 → K 1 i j = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
      (r s : Qubit) : ∃ z : ℂ, (gBlk g r 0)ᴴ * gBlk g s 0 = z • 1 := by
    obtain ⟨h, hh, V, u, rh, sh, hV, hNorm, hBlk, hProbe⟩ := hProbes g hg
    apply ctx_passive_column_grams_scalar_of_isolated_twoSite_probe
      ctx H hH hDiag hConn a b hab hKern w hω g h hg hh V u hV hNorm hBlk 0 rh sh ?_ r s
    refine ⟨hProbe.1, fun t ht => ?_⟩
    fin_cases t
    · exact (ht rfl).elim
    · exact hProbe.2
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρM hρM
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨x, hx⟩ := hGram g hg 0 0
  obtain ⟨y, hy⟩ := hGram g hg 0 1
  obtain ⟨z, hz⟩ := hGram gᴴ hAdj 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact ⟨x, y, z, hx, hy, hz⟩

theorem ctx_diagonal_not_gie_of_passive_siteA_isolated_twoSite_probes
    (m : ConcreteSemantics.Model)
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        localLiftB h ∈ ctx.G ∧
        ∃ (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
          (u : Qubit → (Qubit × B) → Qubit → ℂ) (rh sh : Qubit),
          (∀ t, (V t)ᴴ * V t = 1) ∧ (∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1) ∧
          (∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r)) ∧
          let K (t : Qubit) := (V t)ᴴ *
            (∑ j : Qubit, (w (t,j) : ℂ) • ((gBlk h sh j)ᴴ * gBlk h rh j)) * V t
          K 0 a b ≠ 0 ∧ ∀ i j, H i j ≠ 0 → K 1 i j = 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_diagonal_ppt_of_passive_siteA_isolated_twoSite_probes
    ctx H hH hDiag hConn a b hab hKern w hw hω hProbes word hMem ρM.matrix ρM.positive

/-- A commuting beta transport and an opposing sector flip on the same
weighted signed-four-cycle axis are incompatible. The flip makes the
two-site coefficient nonzero even at balanced marginal weights. -/
theorem ctx_weightedSignedC4_beta_false_of_commuting_and_flipping_transports
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hGh : (Matrix.diagonal d + γ • H).IsHermitian)
    (hGs : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0,0) * w (1,1) - w (0,1) * w (1,0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (F : ActiveSliceFormGen (Matrix.diagonal d + γ • H) g)
    (L : ActiveSliceFormGen (Matrix.diagonal d + γ • H) h)
    (hIP : ‖vecIP F.u0p F.u0m‖ < 1) (hIL : ‖vecIP L.u0p L.u0m‖ < 1)
    (hBeta : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hComm : F.W * (Matrix.diagonal d + γ • H) * F.Wᴴ = Matrix.diagonal d + γ • H)
    (hFlip : L.Wᴴ * (Matrix.diagonal d + γ • H) * L.W = -(Matrix.diagonal d + γ • H)) :
    False := by
  let G := Matrix.diagonal d + γ • H
  let Hc := weightedSignedC4H C.cs C.sn
  let dc := Matrix.diagonal (d ∘ C.e)
  have hDiagCanon : C.toCanon (Matrix.diagonal d) = dc := by
    ext i j
    rw [C.toCanon_apply]
    by_cases hij : i = j
    · subst j
      have hp := C.hφ i
      simp only [Matrix.diagonal_apply_eq, dc, Function.comp_apply]
      linear_combination d (C.e i) * hp
    · simp [dc, Matrix.diagonal_apply_ne _ hij, Matrix.diagonal_apply_ne _ (C.e.injective.ne hij)]
  have hGc : C.toCanon G = dc + (γ * (C.α : ℂ)) • Hc := by
    change C.toCanon (Matrix.diagonal d + γ • H) = _
    have hHc : C.toCanon H = (C.α : ℂ) • Hc := C.hEq
    rw [C.toCanon_add, C.toCanon_smul, hDiagCanon, hHc, smul_smul]
  have hEdge : C.toCanon G 0 2 ≠ 0 := by
    rw [hGc]
    change (Matrix.diagonal (d ∘ C.e) + (γ * (C.α : ℂ)) • Hc) 0 2 ≠ 0
    simp only [Matrix.add_apply, Matrix.diagonal_apply_ne _ (by decide : (0 : Fin 4) ≠ 2),
      zero_add, Matrix.smul_apply, smul_eq_mul, Hc, weightedSignedC4H]
    exact mul_ne_zero (mul_ne_zero hγ (Complex.ofReal_ne_zero.mpr C.hα))
      (Complex.ofReal_ne_zero.mpr C.hcs_ne)
  have hOne : C.toCanon (1 : CMatrix (Qubit × B) (Qubit × B)) = 1 := by
    unfold WeightedSignedC4Gauge.toCanon
    rw [Matrix.submatrix_one_equiv, Matrix.mul_one, C.diag_unitary_left]
  have hCGh : (C.toCanon G).IsHermitian := by
    show (C.toCanon G)ᴴ = C.toCanon G
    rw [← C.toCanon_conjTranspose, hGh.eq]
  have hCGs : C.toCanon G * C.toCanon G = 1 := by
    rw [← C.toCanon_mul, show G * G = 1 from hGs, hOne]
  obtain ⟨ct, st, hct, hst, hTilt⟩ : ∃ ct st : ℝ,
      ct ^ 2 + st ^ 2 = 1 ∧ st ≠ 0 ∧ C.toCanon G = tiltedGt C.cs C.sn ct st := by
    rcases weightedSignedC4_involution_dichotomy C.cs C.sn C.hcs C.hcs_ne C.hsn_ne
      (C.toCanon G) ⟨_, _, hGc⟩ hCGh hCGs with ⟨s, _, hs⟩ | hT
    · exact (hEdge (hs ▸ Matrix.diagonal_apply_ne _ (by decide))).elim
    · exact hT
  have hNe : H ≠ 0 := by
    intro hz
    have he : C.toCanon H = (C.α : ℂ) • Hc := C.hEq
    have hZero : C.toCanon (0 : CMatrix (Qubit × B) (Qubit × B)) = 0 := by
      have hsub : (0 : CMatrix (Qubit × B) (Qubit × B)).submatrix C.e C.e = 0 := rfl
      unfold WeightedSignedC4Gauge.toCanon
      rw [hsub, Matrix.mul_zero, Matrix.zero_mul]
    have hHz : C.toCanon H = 0 := (congrArg C.toCanon hz).trans hZero
    have hEntry := congrFun (congrFun (he.symm.trans hHz) (0 : Fin 4)) (2 : Fin 4)
    exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα)
      (Complex.ofReal_ne_zero.mpr C.hcs_ne)) hEntry
  let B₀ : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (w (0,i) : ℂ))
  let B₁ : CMatrix Qubit Qubit := Matrix.diagonal (fun i => (w (1,i) : ℂ))
  have hIndep (z t : ℂ) (he : z • B₀ + t • B₁ = 0) : z = 0 ∧ t = 0 := by
    have he₀ : z * (w (0,0) : ℂ) + t * (w (1,0) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 0) 0
    have he₁ : z * (w (0,1) : ℂ) + t * (w (1,1) : ℂ) = 0 := by
      simpa [B₀, B₁] using congrFun (congrFun he 1) 1
    have hne : (w (0,0) : ℂ) * w (1,1) - (w (0,1) : ℂ) * w (1,0) ≠ 0 := by exact_mod_cast hDet
    constructor
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (1,1) : ℂ) * he₀ - (w (1,0) : ℂ) * he₁
    · apply (mul_eq_zero.mp ?_).resolve_right hne
      linear_combination (w (0,0) : ℂ) * he₁ - (w (0,1) : ℂ) * he₀
  have hType (i j k l : Qubit) : ctx.ω.matrix (i,j) (k,l) =
      if i = k then (if i = 0 then B₀ j l else B₁ j l) else 0 := by
    rw [hω]
    fin_cases i <;> fin_cases k <;> simp [B₀, B₁, Matrix.diagonal_apply, Prod.mk.injEq]
  let p (i : Qubit) := w (i,0) + w (i,1)
  have hp (i : Qubit) : 0 < p i := by
    by_contra! hn
    have h0 : w (i,0) = 0 := by dsimp only [p] at hn; linarith [hw (i,0), hw (i,1)]
    have h1 : w (i,1) = 0 := by dsimp only [p] at hn; linarith [hw (i,0), hw (i,1)]
    fin_cases i
    · exact hDet (by change w (0,0) = 0 at h0; change w (0,1) = 0 at h1; simp [h0, h1])
    · exact hDet (by change w (1,0) = 0 at h0; change w (1,1) = 0 at h1; simp [h0, h1])
  have hpSum : p 0 + p 1 = 1 := by
    have he := ctx.ω.trace_one
    rw [hω] at he
    simp only [Matrix.trace_diagonal, Fintype.sum_prod_type, Fin.sum_univ_two] at he
    exact_mod_cast he
  have hMarg (i j : Qubit) : matterMarginalA ctx.ω.matrix i j =
      if i = j then (if i = 0 then (p 0 : ℂ) else (p 1 : ℂ)) else 0 := by
    fin_cases i <;> fin_cases j <;> simp [matterMarginalA, hω, Fin.sum_univ_two, p, Prod.mk.injEq]
  refine HeadlineShadowGQuantumB2Ge3Closure.ctx_weightedSignedC4_beta_pair_false_of_commuting_transport
    ctx H hH hDiag hNe C hKern w hω B₀ B₁ hIndep hType (p 0) (p 1) (hp 0) (hp 1) hpSum hMarg
    G hGh hGs g h hg hh F hIP hBeta hComm L hIL (-1) (Or.inr rfl) ?_ ?_ ct st hct hst hTilt
  · simpa only [Complex.ofReal_neg, Complex.ofReal_one, neg_one_smul] using hFlip
  · right
    dsimp only [p] at hpSum
    linarith

open HeadlineShadowGQuantumB2R12ClockedGraphs (ketBra)

private def insertMatterRay {M : Type*} [DecidableEq M] (ψ : Qubit → ℂ) :
    Matrix (Whole M) (Qubit × M) ℂ :=
  Matrix.of fun x y => ψ x.1.1 * (1 : CMatrix (Qubit × M) (Qubit × M)) (x.1.2,x.2) y

private theorem insertMatterRay_mul_apply {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Qubit → ℂ) (R : CMatrix (Qubit × M) (Qubit × M))
    (a b : Qubit) (i : M) (y : Qubit × M) :
    (insertMatterRay ψ * R : Matrix (Whole M) (Qubit × M) ℂ) ((a,b),i) y = ψ a * R (b,i) y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (b,i)]
  · simp [insertMatterRay]
  · intro z _ hz
    simp [insertMatterRay, Matrix.one_apply_ne (Ne.symm hz)]
  · simp

private theorem insertMatterRay_sandwich {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Qubit → ℂ) (R : CMatrix (Qubit × M) (Qubit × M))
    (a b c d : Qubit) (i j : M) :
    ((insertMatterRay ψ * R : Matrix (Whole M) (Qubit × M) ℂ) * (insertMatterRay (M := M) ψ)ᴴ :
      Matrix (Whole M) (Whole M) ℂ) ((a,b),i) ((c,d),j) =
      (ψ a * star (ψ c)) * R (b,i) (d,j) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (d,j)]
  · rw [insertMatterRay_mul_apply]
    simp only [Matrix.conjTranspose_apply, insertMatterRay, Matrix.of_apply,
      Matrix.one_apply_eq, mul_one]
    ring
  · intro z _ hz
    simp [Matrix.conjTranspose_apply, insertMatterRay, Matrix.one_apply_ne (Ne.symm hz)]
  · simp

private theorem insertMatterRay_kronecker {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Qubit → ℂ) (τ : CMatrix Qubit Qubit) (X : CMatrix M M) :
    (ketBra ψ ψ ⊗ₖ τ) ⊗ₖ X =
      (insertMatterRay ψ * (τ ⊗ₖ X) : Matrix (Whole M) (Qubit × M) ℂ) *
        (insertMatterRay (M := M) ψ)ᴴ := by
  ext ⟨⟨a,b⟩,i⟩ ⟨⟨c,d⟩,j⟩
  rw [insertMatterRay_sandwich]
  simp only [ketBra, Matrix.kroneckerMap_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  ring

private theorem localLiftB_mul_insertMatterRay {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Qubit → ℂ) (h : CMatrix (Qubit × M) (Qubit × M)) :
    localLiftB h * insertMatterRay ψ = insertMatterRay ψ * h := by
  ext ⟨⟨a,b⟩,i⟩ ⟨d,j⟩
  rw [insertMatterRay_mul_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [insertMatterRay, Matrix.of_apply, HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single d]
    · simp only [Matrix.one_apply, Prod.mk.injEq, true_and, mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single j]
      · simp [mul_comm]
      · intro k _ hk
        rw [if_neg hk]
      · simp
    · intro t _ ht
      apply Finset.sum_eq_zero
      intro k _
      simp [ht]
    · simp
  · intro t _ ht
    simp [Ne.symm ht]
  · simp

private theorem localLiftA_mul_insertMatterRay {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ a c, gBlk g a c = Matrix.diagonal (fun i => U i a c))
    (ψ φ : Qubit → ℂ) (z : M → ℂ) (hRay : ∀ i, U i *ᵥ ψ = z i • φ) :
    localLiftA g * insertMatterRay ψ =
      insertMatterRay φ * Matrix.diagonal (fun i : Qubit × M => z i.2) := by
  ext ⟨⟨a,b⟩,i⟩ ⟨d,j⟩
  have hEval : (localLiftA g * insertMatterRay ψ : Matrix (Whole M) (Qubit × M) ℂ)
      ((a,b),i) (d,j) =
      ∑ c : Qubit, (if b = d then gBlk g a c i j else 0) * ψ c := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
    apply Finset.sum_congr rfl
    intro c _
    rw [Finset.sum_eq_single d]
    · rw [Finset.sum_eq_single j]
      · simp [insertMatterRay, gBlk]
      · intro k _ hk
        simp [insertMatterRay, Matrix.one_apply, hk]
      · simp
    · intro e _ he
      apply Finset.sum_eq_zero
      intro k _
      simp [insertMatterRay, Matrix.one_apply, he]
    · simp
  rw [hEval, insertMatterRay_mul_apply]
  by_cases hb : b = d
  · subst d
    by_cases hij : i = j
    · subst j
      simp only [hU, Matrix.diagonal_apply_eq]
      have he := congrFun (hRay i) a
      simpa only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, mul_comm (z i) (φ a)]
        using he
    · simp [hU, Prod.mk.injEq, hij]
  · simp [hb, Prod.mk.injEq]

private theorem rectangular_sandwich_assoc {n m : Type*} [Fintype n] [Fintype m]
    (W : Matrix n n ℂ) (J : Matrix n m ℂ) (X : Matrix m m ℂ) :
    W * (J * X * Jᴴ) * Wᴴ = (W * J) * X * (W * J)ᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem rectangular_sandwich_nested {n m : Type*} [Fintype n] [Fintype m]
    (J : Matrix n m ℂ) (X R : Matrix m m ℂ) :
    (J * R) * X * (J * R)ᴴ = J * (R * X * Rᴴ) * Jᴴ := by
  simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- For a pure preparation on a mediator-diagonal site, a nonzero
cross-site probe locks the populated qubit ray. Local product closure
propagates that ray through arbitrary interleavings. The other matter
qubit and the mediator can both have mixed preparations. -/
theorem ctx_pure_product_ppt_of_mediatorDiag_siteA_nonzero_cross_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → ℂ) (hψ : ψ ≠ 0)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit)
    (hProbe : (partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  let A := CMatrix (Qubit × M) (Qubit × M)
  let V := localLiftB h
  let E (W : CMatrix (Whole M) (Whole M)) (i j : M) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
  let K (i j : M) := partialTraceRight (h * (τ ⊗ₖ matUnit j i) * hᴴ) rB sB
  have hE (L : CMatrix (Whole M) (Whole M)) (hL : L ∈ ctx.G)
      (i j k l : M) (hij : H i j ≠ 0) (hkl : H k l ≠ 0) (r s : Qubit) :
      H k l * E L i j r s = H i j * E L k l r s :=
    ctx_matter_matUnit_edge_ratio ctx H hDiag hKern L hL i j k l
      (fun e => hij (e ▸ hDiag j)) (fun e => hkl (e ▸ hDiag l)) (r,rB) (s,sB)
  have hSingle (i j : M) : E V i j = K i j • ketBra ψ ψ := by
    let J := insertMatterRay (M := M) ψ
    let X := τ ⊗ₖ matUnit j i
    have hLift : V * J = J * h := localLiftB_mul_insertMatterRay ψ h
    have hFact : V * (J * X * Jᴴ) * Vᴴ = J * (h * X * hᴴ) * Jᴴ := by
      rw [rectangular_sandwich_assoc, hLift]
      exact rectangular_sandwich_nested J X h
    ext r s
    change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ matUnit j i) * Vᴴ) (r,rB) (s,sB) = _
    rw [hω, insertMatterRay_kronecker, hFact]
    simp only [partialTraceRight, J, insertMatterRay_sandwich, K, X, Matrix.smul_apply,
      smul_eq_mul, ketBra, Matrix.vecMulVec_apply, Pi.star_apply, ← Finset.mul_sum]
    ring
  obtain ⟨t, ht⟩ : ∃ t : Qubit, ψ t ≠ 0 := by
    by_contra! hz
    exact hψ (funext hz)
  have hKref : K a b ≠ 0 := by
    intro hz
    apply hProbe
    change E V a b = 0
    rw [hSingle, hz, zero_smul]
  have hK (i j : M) (hij : H i j ≠ 0) : K i j ≠ 0 := by
    intro hz
    have he := hE V hh i j a b hij hab t t
    rw [hSingle, hSingle, hz, zero_smul, Matrix.zero_apply, mul_zero] at he
    simp only [Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply, Pi.star_apply] at he
    exact (mul_ne_zero hij (mul_ne_zero hKref (mul_ne_zero ht (star_ne_zero.mpr ht)))) he.symm
  let U (g : A) (i : M) : CMatrix Qubit Qubit :=
    Matrix.of fun r s => gBlk g r s i i
  have hU (g : A) (hg : localLiftA g ∈ ctx.G) (r s : Qubit) :
      gBlk g r s = Matrix.diagonal (fun i => U g i r s) := by
    obtain ⟨F, hF⟩ := hDiagA g hg
    rw [mediatorDiag_gBlk g F hF r s]
    congr 1
    funext i
    simp [U, mediatorDiag_gBlk g F hF r s]
  let v (g : A) (i : M) := U g i *ᵥ ψ
  have hVne (g : A) (hg : localLiftA g ∈ ctx.G) (i : M) : v g i ≠ 0 := by
    have hinv := mediatorDiag_fibre_unitary g
      (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) (U g) (hU g hg) i
    intro hz
    apply hψ
    have he := congrArg (fun x => (U g i)ᴴ *ᵥ x) hz
    change (U g i)ᴴ *ᵥ (U g i *ᵥ ψ) = (U g i)ᴴ *ᵥ 0 at he
    rwa [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec, Matrix.mulVec_zero] at he
  have hRay (g : A) (hg : localLiftA g ∈ ctx.G) (i : M) :
      ∃ z : ℂ, z ≠ 0 ∧ v g i = z • v g a := by
    let W := V * localLiftA g
    have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hg
    have hEnt (j k : M) (r s : Qubit) :
        E W j k r s = K j k * (v g k r * star (v g j s)) := by
      have hf := output_matUnit_fibre_composition ctx.ω.matrix g h (U g) (hU g hg) j k rB sB
      change E W j k = U g k * E V j k * (U g j)ᴴ at hf
      rw [hf, hSingle, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
      congr 1
      simp only [v, Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
        ketBra, Matrix.vecMulVec_apply, Pi.star_apply, Fin.sum_univ_two, star_add, star_mul']
      ring
    have hStep (j k : M) (hjk : graphAdj H j k) :
        ∃ z : ℂ, z ≠ 0 ∧ v g k = z • v g j := by
      have hkj := graphAdj_symm H hH hjk
      obtain ⟨u, hu⟩ : ∃ u : Qubit, v g j u ≠ 0 := by
        by_contra! he
        exact hVne g hg j (funext he)
      let x := H k j * K j k * star (v g j u)
      let y := H j k * K k j * star (v g k u)
      have hx : x ≠ 0 :=
        mul_ne_zero (mul_ne_zero hkj.2 (hK j k hjk.2)) (star_ne_zero.mpr hu)
      have he (r : Qubit) : x * v g k r = y * v g j r := by
        have hEq := hE W hW j k k j hjk.2 hkj.2 r u
        rw [hEnt, hEnt] at hEq
        dsimp only [x, y]
        linear_combination hEq
      have hz : v g k = (x⁻¹ * y) • v g j := by
        funext r
        change v g k r = (x⁻¹ * y) * v g j r
        rw [mul_assoc, ← he r, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      refine ⟨x⁻¹ * y, fun h0 => hVne g hg k ?_, hz⟩
      simpa only [h0, zero_smul] using hz
    induction hConn a i with
    | refl => exact ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
    | @tail j k _ he ih =>
      obtain ⟨x, hx, hj⟩ := ih
      obtain ⟨y, hy, hk⟩ := hStep j k he
      exact ⟨y * x, mul_ne_zero hy hx, by rw [hk, hj, smul_smul]⟩
  have hUMul (g f : A) (hg : localLiftA g ∈ ctx.G) (hf : localLiftA f ∈ ctx.G) (i : M) :
      U (g * f) i = U g i * U f i := by
    ext r s
    exact mediatorDiag_block_mul g f (U g) (U f) (hU g hg) (hU f hf) i r s
  have hWord : ∃ f : A, localLiftA f ∈ ctx.G ∧ ∃ R : A,
      localCircuit word * insertMatterRay ψ = insertMatterRay (v f a) * R := by
    induction word using List.reverseRecOn with
    | nil =>
      refine ⟨1, by simpa only [localLiftA_one] using ctx.hG_one, 1, ?_⟩
      have hUone : U 1 a = 1 := by
        ext r s
        change (1 : CMatrix (Qubit × M) (Qubit × M)) (r,a) (s,a) =
          (1 : CMatrix Qubit Qubit) r s
        simp only [Matrix.one_apply, Prod.mk.injEq, and_true]
      change (1 : Matrix (Whole M) (Whole M) ℂ) * insertMatterRay ψ =
        insertMatterRay (v 1 a) * (1 : Matrix (Qubit × M) (Qubit × M) ℂ)
      rw [Matrix.one_mul, Matrix.mul_one]
      simp only [v, hUone, Matrix.one_mulVec]
    | append_singleton word l ih =>
      obtain ⟨f, hf, R, hR⟩ := ih fun k hk => hMem k (List.mem_append_left [l] hk)
      have hl : l.toMatrix ∈ ctx.G := hMem l (List.mem_append_right _ (List.mem_singleton_self _))
      have hAppend : localCircuit (word ++ [l]) = l.toMatrix * localCircuit word := by
        rw [localCircuit_append]
        simp [localCircuit]
      cases l with
      | siteB h' =>
        refine ⟨f, hf, h' * R, ?_⟩
        rw [hAppend, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, LocalLetter.toMatrix,
          localLiftB_mul_insertMatterRay, Matrix.mul_assoc]
      | siteA g =>
        change localLiftA g ∈ ctx.G at hl
        have hgf : localLiftA (g * f) ∈ ctx.G := by
          rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
          exact ctx.hG_mul _ hl _ hf
        choose x hx hxf using hRay f hf
        choose y _ hygf using hRay (g * f) hgf
        let z (i : M) := (x i)⁻¹ * y i
        have hMove (i : M) : U g i *ᵥ v f a = z i • v (g * f) a := by
          have he : U g i *ᵥ v f i = v (g * f) i := by
            simp only [v, ← Matrix.mulVec_mulVec, hUMul g f hl hf]
          rw [hxf i, Matrix.mulVec_smul, hygf i] at he
          calc
            _ = (x i)⁻¹ • (x i • (U g i *ᵥ v f a)) := by
              rw [smul_smul, inv_mul_cancel₀ (hx i), one_smul]
            _ = _ := by rw [he, smul_smul]
        refine ⟨g * f, hgf, Matrix.diagonal (fun i : Qubit × M => z i.2) * R, ?_⟩
        rw [hAppend, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, LocalLetter.toMatrix,
          localLiftA_mul_insertMatterRay g (U g) (hU g hl) _ _ z hMove, Matrix.mul_assoc]
  obtain ⟨f, _, R, hR⟩ := hWord
  let ϕ := v f a
  let Y := R * (τ ⊗ₖ ρM) * Rᴴ
  have hOut :
      localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ =
        (insertMatterRay ϕ * Y : Matrix (Whole M) (Qubit × M) ℂ) * (insertMatterRay (M := M) ϕ)ᴴ := by
    rw [hω, insertMatterRay_kronecker, rectangular_sandwich_assoc, hR]
    exact rectangular_sandwich_nested (insertMatterRay (M := M) ϕ) (τ ⊗ₖ ρM) R
  apply isPSDProductSum_ppt
  rw [hOut]
  have hReturn : partialTraceRight ((insertMatterRay ϕ * Y : Matrix (Whole M) (Qubit × M) ℂ) * (insertMatterRay (M := M) ϕ)ᴴ) =
      ketBra ϕ ϕ ⊗ₖ partialTraceRight Y := by
    ext ⟨r,s⟩ ⟨u,t⟩
    simp only [partialTraceRight, insertMatterRay_sandwich, ketBra, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [hReturn]
  apply isPSDProductSum_single
  · exact Matrix.posSemidef_vecMulVec_self_star ϕ
  · exact partialTraceRight_positive _ ((hτ.kronecker hρM).mul_mul_conjTranspose_same R)

theorem ctx_pure_product_not_gie_of_mediatorDiag_siteA_nonzero_cross_probe
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → ℂ) (hψ : ψ ≠ 0)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (hDiagA : ∀ g, localLiftA g ∈ ctx.G → IsMediatorDiag g)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (rB sB : Qubit)
    (hProbe : (partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_pure_product_ppt_of_mediatorDiag_siteA_nonzero_cross_probe
    ctx H hH hDiag hConn a b hab hKern ψ hψ τ hτ hω hDiagA h hh rB sB hProbe
    word hMem ρM.matrix ρM.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster
