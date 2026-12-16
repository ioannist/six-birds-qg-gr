import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

/-! Mixed-word edge constraints for the large-component G16 branch. -/

noncomputable section

set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close

open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit
open SixBirdsQGGR.Verdict.HeadlineShadowGDecision
open SixBirdsQGGR.Verdict.HeadlineShadowGQFTExclusion
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumContext
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2GraphDispatch
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Repair
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3PureChoi
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

open private r3_rank0_Sminus_point_A3_eq r3_gate_obs_in_L_complex from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Full
open private weightedBusEffect weightedB_trace
  monomial_columns_of_empty_split liftA_mem_swap_iff swap_kernel
  r3_ge3_tilted_split_or_local_empty diag_pauliZ_tensor_one pure_supported_block_ppt from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16AndLe2

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

local notation "M" => Qubit × B
local notation "Gate" => CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))

private theorem g16_pauli_offdiag_blocks
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ (P : CMatrix Qubit Qubit) (κ : ℂ), κ ≠ 0 ∧
      ∀ i j, (∃ k, H i k ≠ 0) → i ≠ j → ∀ a b,
        (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, j) =
          (1 : CMatrix Qubit Qubit) a b * (κ * H i j) := by
  let pkg := r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg
  let F := pkg.1
  change IsR3G16Gate F at hG16
  obtain ⟨v₁, v₂, v₃, hon, hc₁, hc₂, hb, hc₃, hNoniso, _⟩ := hG16
  refine ⟨pauliVec v₃, ((F.cK v₃ / 2 : ℝ) : ℂ),
    Complex.ofReal_ne_zero.mpr (div_ne_zero hc₃ two_ne_zero), ?_⟩
  intro i j ⟨k, hik⟩ hne a b
  have hk : i ≠ k := fun e => hik (e ▸ hDiag i)
  have hc : compOf H hH i = compOf H hH k :=
    (compOf_eq_iff H hH i k).mpr (Relation.ReflTransGen.single ⟨hk, hik⟩)
  obtain ⟨hA, hE⟩ := r3_rank0_Sminus_point_A3_eq F v₁ v₂ v₃ hon hc₁ hc₂
    (hb v₁) (hb v₂) hc₃ i (hNoniso (compOf H hH i) i k rfl hc.symm hik i rfl) j hne
  have hB (x y : M) (hxy : x ≠ y) : F.B v₃ x y = 0 := by
    rw [F.hB, hb, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy]
  have hHerm : (gᴴ * (pauliVec v₃ ⊗ₖ (1 : CMatrix M M)) * g).IsHermitian := by
    rw [Matrix.IsHermitian]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_one,
      (pauliVec_herm v₃).eq, Matrix.mul_assoc]
  fin_cases a <;> fin_cases b
  · simpa using (pkg.2.1 v₃ i j).symm.trans hA
  · simpa using (pkg.2.2.1 v₃ i j).symm.trans (hB i j hne)
  · have he := congrFun (congrFun hHerm.eq (1, i)) (0, j)
    rw [Matrix.conjTranspose_apply, ← pkg.2.2.1 v₃ j i, hB j i hne.symm, star_zero] at he
    simpa using he.symm
  · simpa using (pkg.2.2.2 v₃ i j).symm.trans hE

private theorem g16_pauli_edge_blocks
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    ∃ (P : CMatrix Qubit Qubit) (κ : ℂ), κ ≠ 0 ∧
      ∀ i j, H i j ≠ 0 → ∀ a b,
        (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, i) (b, j) =
          (1 : CMatrix Qubit Qubit) a b * (κ * H i j) := by
  obtain ⟨P, κ, hκ, h⟩ := g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice g hg hG16
  exact ⟨P, κ, hκ, fun i j he => h i j ⟨j, he⟩ (fun en => he (en ▸ hDiag i))⟩

omit [Nonempty B] in
private theorem monomial_liftB_effect_at_pair
    (h : CMatrix (Qubit × M) (Qubit × M)) (π : M → M) (U : M → CMatrix Qubit Qubit)
    (Y : CMatrix (Whole M) (Whole M)) (O : CMatrix Qubit Qubit) (k₀ : ℂ)
    (i j : M)
    (hi : ∀ b' m' b, h (b', m') (b, i) = if m' = π i then U i b' b else 0)
    (hj : ∀ b' m' b, h (b', m') (b, j) = if m' = π j then U j b' b else 0)
    (hY : ∀ a b a' b', Y ((a, b), π i) ((a', b'), π j) =
      (1 : CMatrix Qubit Qubit) a a' * O b b' * k₀) :
    ∀ a b a' b', ((localLiftB h)ᴴ * Y * localLiftB h) ((a, b), i) ((a', b'), j) =
      (1 : CMatrix Qubit Qubit) a a' * ((U i)ᴴ * O * U j) b b' * k₀ := by
  let L := localLiftB h
  have hEntry (r s r' s' : Qubit) (k k' : M) (hc : k' = i ∨ k' = j) :
      L ((r, s), k) ((r', s'), k') = if r = r' ∧ k = π k' then U k' s s' else 0 := by
    have hCol : h (s, k) (s', k') = if k = π k' then U k' s s' else 0 := by
      rcases hc with rfl | rfl
      · exact hi ..
      · exact hj ..
    rw [show L = localLiftB h from rfl, HeadlineShadowGQFTExclusion.localLiftB_apply, hCol]
    by_cases hr : r = r' <;> by_cases hk : k = π k' <;> simp [hr, hk]
  have hEntryI (r s r' s' : Qubit) (k : M) :
      L ((r, s), k) ((r', s'), i) = if r = r' ∧ k = π i then U i s s' else 0 :=
    hEntry r s r' s' k i (Or.inl rfl)
  have hEntryJ (r s r' s' : Qubit) (k : M) :
      L ((r, s), k) ((r', s'), j) = if r = r' ∧ k = π j then U j s s' else 0 :=
    hEntry r s r' s' k j (Or.inr rfl)
  intro a b a' b'
  have hR (p : Path) (k : M) :
      (Y * L) (p, k) ((a', b'), j) = ∑ q : Qubit,
        Y (p, k) ((a', q), π j) * U j q b' := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hIn (r s : Qubit) :
        ∑ m, Y (p, k) ((r, s), m) * L ((r, s), m) ((a', b'), j) =
        if r = a' then Y (p, k) ((r, s), π j) * U j s b' else 0 := by
      by_cases hr : r = a'
      · rw [if_pos hr, Finset.sum_eq_single (π j) (by
          intro m _ hm; simp [hEntryJ, hm]) (by simp)]
        simp [hEntryJ, hr]
      · simp [hEntryJ, hr]
    rw [Fintype.sum_prod_type (f := fun t : Path =>
      ∑ m : M, Y (p, k) (t, m) * L (t, m) ((a', b'), j))]
    simp_rw [hIn]
    rw [Finset.sum_eq_single a']
    · simp
    · intro r _ hr; simp [hr]
    · simp
  change (Lᴴ * Y * L) ((a, b), i) ((a', b'), j) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type]
  have hIn (r s : Qubit) :
      ∑ m, Lᴴ ((a, b), i) ((r, s), m) * (Y * L) ((r, s), m) ((a', b'), j) =
      if r = a then star (U i s b) * (Y * L) ((r, s), π i) ((a', b'), j) else 0 := by
    by_cases hr : r = a
    · rw [if_pos hr, Finset.sum_eq_single (π i) (by
        intro m _ hm; simp [Matrix.conjTranspose_apply, hEntryI, hm]) (by simp)]
      simp [Matrix.conjTranspose_apply, hEntryI, hr]
    · simp [Matrix.conjTranspose_apply, hEntryI, hr]
  rw [Fintype.sum_prod_type (f := fun t : Path =>
    ∑ m : M, Lᴴ ((a, b), i) (t, m) * (Y * L) (t, m) ((a', b'), j))]
  simp_rw [hIn]
  rw [Finset.sum_eq_single a]
  · simp only [if_true, hR, hY, Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  · intro r _ hr; simp [hr]
  · simp


private theorem monomial_effect_at_edge
    (ctx : QuantumContext B) (g h : Gate)
    (π : M → M) (U : M → CMatrix Qubit Qubit)
    (P O : CMatrix Qubit Qubit) (i j : M) (k : ℂ)
    (hi : ∀ b' m' b, h (b', m') (b, i) = if m' = π i then U i b' b else 0)
    (hj : ∀ b' m' b, h (b', m') (b, j) = if m' = π j then U j b' b else 0)
    (hAt : ∀ a b, (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, π i) (b, π j) =
      (1 : CMatrix Qubit Qubit) a b * k) :
    weightedBusEffect ctx.ω.matrix
      ((localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
        (localLiftA g * localLiftB h)) i j =
      Matrix.trace ((U j * reducedA_r3 ctx.swap.ω.matrix * (U i)ᴴ) * O) * k := by
  let G := localLiftA g
  let L := localLiftB h
  let Y := Gᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * G
  let OB : CMatrix (Whole M) (Whole M) :=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)
  have hY : Y = OB * localLiftA (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) := by
    have hFac : (P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M) =
        OB * localLiftA (P ⊗ₖ (1 : CMatrix M M)) := by
      simp only [OB, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    have hc : Gᴴ * OB = OB * Gᴴ := by
      dsimp only [G]
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact localLiftA_comm_siteB gᴴ O
    simp only [Y, hFac, ← Matrix.mul_assoc, hc, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      G, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
  have hY' (a b a' b' : Qubit) :
      Y ((a, b), π i) ((a', b'), π j) = (1 : CMatrix Qubit Qubit) a a' * O b b' * k := by
    rw [hY, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [OB, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      HeadlineShadowGQFTExclusion.localLiftA_apply, hAt]
  have hObs : (G * L)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * L) = Lᴴ * Y * L := by
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change weightedBusEffect ctx.ω.matrix ((G * L)ᴴ * _ * (G * L)) i j = _
  rw [hObs]
  have hTrace : Matrix.trace ((U j * reducedA_r3 ctx.swap.ω.matrix * (U i)ᴴ) * O) =
      Matrix.trace (reducedA_r3 ctx.swap.ω.matrix * ((U i)ᴴ * O * U j)) := by
    rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm (U j), Matrix.mul_assoc]
  rw [hTrace, ← weightedB_trace ctx]
  simp only [weightedBusEffect, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rcases p with ⟨a', b'⟩
  rcases q with ⟨a, b⟩
  rw [monomial_liftB_effect_at_pair h π U Y O k i j hi hj hY']
  ring

/-- The signed G16 probe detects the support of every edge after a monomial B
letter. The same probe gives one normalized B matrix across all ordered edges. -/
theorem r3_g16_monomial_siteB_edge_law
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0) :
    (∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0) ∧
    ∃ R : CMatrix Qubit Qubit, ∀ i j, H i j ≠ 0 →
      (H (π i) (π j) / H i j) • (U j * reducedA_r3 ctx.swap.ω.matrix * (U i)ᴴ) = R := by
  obtain ⟨P, κ, hκ, hAt⟩ := g16_pauli_edge_blocks ctx H hH hDiag hNe hKern hSlice g hg hG16
  let W := localLiftA g * localLiftB h
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hLaw (O : CMatrix Qubit Qubit) : ∃ t : ℂ, ∀ i j, H (π i) (π j) ≠ 0 →
      Matrix.trace ((U j * σ * (U i)ᴴ) * O) * (κ * H (π i) (π j)) = t * H i j := by
    obtain ⟨d, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W
      (ctx.hG_mul _ hg _ hhG) (P ⊗ₖ O)
    refine ⟨t, fun i j hij => ?_⟩
    have hne : i ≠ j := fun he => hij (he ▸ hDiag (π i))
    have he := congrFun (congrFun ht i) j
    change weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) i j =
      (Matrix.diagonal d + t • H) i j at he
    rw [show W = localLiftA g * localLiftB h from rfl,
      monomial_effect_at_edge ctx g h π U P O i j _ (fun _ _ _ => hh ..)
        (fun _ _ _ => hh ..) (hAt _ _ hij)] at he
    simpa [σ, Matrix.diagonal_apply_ne _ hne, smul_eq_mul] using he
  have hBack (i j : M) (hij : H (π i) (π j) ≠ 0) : H i j ≠ 0 := by
    obtain ⟨t, ht⟩ := hLaw (U i * (U j)ᴴ)
    have he := ht i j hij
    have hProd : (U j * σ * (U i)ᴴ) * (U i * (U j)ᴴ) = U j * σ * (U j)ᴴ := by
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc ((U i)ᴴ), hU, Matrix.one_mul]
    rw [hProd, Matrix.trace_mul_comm, ← Matrix.mul_assoc ((U j)ᴴ),
      hU, Matrix.one_mul, reducedA_r3_trace_one ctx.swap.ω, one_mul] at he
    exact fun hz => mul_ne_zero hκ hij (by simpa [hz] using he)
  let S := Finset.univ.filter (fun p : M × M => H p.1 p.2 ≠ 0)
  let e : M × M ≃ M × M := Equiv.prodCongr π π
  have hm : S.map e.symm.toEmbedding ⊆ S := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    have hy' : H y.1 y.2 ≠ 0 := (Finset.mem_filter.mp hy).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hBack _ _ (by simpa [e] using hy')⟩
  have hEq : S.map e.symm.toEmbedding = S := Finset.eq_of_subset_of_card_le hm (by simp)
  have hBoth (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := by
    refine ⟨hBack i j, fun hij => ?_⟩
    have hm' : (i, j) ∈ S.map e.symm.toEmbedding := by rw [hEq]; simp [S, hij]
    obtain ⟨y, hy, he⟩ := Finset.mem_map.mp hm'
    have hy' : e (i, j) = y := by rw [← he, Equiv.toEmbedding_apply, e.apply_symm_apply]
    have hne : H y.1 y.2 ≠ 0 := (Finset.mem_filter.mp hy).2
    rw [← hy'] at hne
    exact hne
  refine ⟨hBoth, ?_⟩
  have hExists : ∃ i j, H i j ≠ 0 := by
    by_contra hn
    push_neg at hn
    exact hNe (Matrix.ext hn)
  obtain ⟨i₀, j₀, h₀⟩ := hExists
  let r (i j : M) := H (π i) (π j) / H i j
  refine ⟨r i₀ j₀ • (U j₀ * σ * (U i₀)ᴴ), fun i j hij => ?_⟩
  apply sub_eq_zero.mp
  apply eq_zero_of_trace_mul_eq_zero
  intro O
  obtain ⟨t, ht⟩ := hLaw O
  have h₁ := ht i j ((hBoth _ _).mpr hij)
  have h₂ := ht i₀ j₀ ((hBoth _ _).mpr h₀)
  simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.trace_sub, Matrix.trace_smul,
    smul_eq_mul, r]
  apply sub_eq_zero.mpr
  field_simp [hij, h₀]
  apply mul_left_cancel₀ hκ
  linear_combination H i₀ j₀ * h₁ - H i j * h₂

private theorem reducedB_isUnit (ctx : QuantumContext B)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix)) :
    IsUnit (reducedA_r3 ctx.swap.ω.matrix) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro x y hxy
  by_contra hne
  have hn : x - y ≠ 0 := fun h => hne (sub_eq_zero.mp h)
  have hZero : (reducedA_r3 ctx.swap.ω.matrix).mulVec (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hr (x - y) hn
  change 0 < (star (x - y) ⬝ᵥ (reducedA_r3 ctx.swap.ω.matrix).mulVec (x - y)).re at hp
  simp [hZero] at hp

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem projective_of_same_neighbor
    (H : CMatrix M M) (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (σ R : CMatrix Qubit Qubit) (hσ : IsUnit σ) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hEdge : ∀ i j, H i j ≠ 0 ↔ H (π i) (π j) ≠ 0)
    (hLaw : ∀ i j, H i j ≠ 0 → (H (π i) (π j) / H i j) • (U j * σ * (U i)ᴴ) = R)
    (i j k : M) (hij : H i j ≠ 0) (hkj : H k j ≠ 0) :
    ∃ z : ℂ, z ≠ 0 ∧ U i = z • U k := by
  let a := H (π i) (π j) / H i j
  let b := H (π k) (π j) / H k j
  have ha : a ≠ 0 := div_ne_zero ((hEdge _ _).mp hij) hij
  have hb : b ≠ 0 := div_ne_zero ((hEdge _ _).mp hkj) hkj
  have e := (hLaw i j hij).trans (hLaw k j hkj).symm
  change a • (U j * σ * (U i)ᴴ) = b • (U j * σ * (U k)ᴴ) at e
  rw [← Matrix.mul_smul, ← Matrix.mul_smul] at e
  have hCanc : σ * (a • (U i)ᴴ) = σ * (b • (U k)ᴴ) := by
    have he := congrArg ((U j)ᴴ * ·) e
    simpa only [← Matrix.mul_assoc, hU, Matrix.one_mul] using he
  have hSc := congrArg (a⁻¹ • ·) (hσ.mul_left_cancel hCanc)
  simp only [smul_smul, inv_mul_cancel₀ ha, one_smul] at hSc
  refine ⟨star (a⁻¹ * b), star_ne_zero.mpr (mul_ne_zero (inv_ne_zero ha) hb), ?_⟩
  simpa only [Matrix.conjTranspose_smul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hSc

private theorem unitary_projective_of_weighted_edge
    (U V T σ : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hσ : σ.PosSemidef) (hσu : IsUnit σ) (hT : T.PosSemidef)
    (z : ℂ) (hz : z ≠ 0) (h : V * σ * Uᴴ = z • T) :
    ∃ q : ℂ, q ≠ 0 ∧ V = q • U := by
  let A := U * σ * Uᴴ
  let B := ‖z‖ • T
  have hA : A.PosSemidef := hσ.mul_mul_conjTranspose_same U
  have hB : B.PosSemidef := hT.smul (norm_nonneg z)
  have hSq : A ^ 2 = B ^ 2 := by
    rw [pow_two, pow_two]
    calc
      _ = (V * σ * Uᴴ)ᴴ * (V * σ * Uᴴ) := by
        simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          hσ.isHermitian.eq, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul,
          ← Matrix.mul_assoc Vᴴ V, hV, Matrix.one_mul]
      _ = _ := by
        have hZ : star z * z = ((‖z‖ * ‖z‖ : ℝ) : ℂ) := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, pow_two]
        rw [h, Matrix.conjTranspose_smul, hT.isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, hZ]
        change _ = ((‖z‖ : ℂ) • T) * ((‖z‖ : ℂ) • T)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  have hEq : A = B := (CFC.sq_eq_sq_iff A B).mp hSq
  let q : ℂ := z / (‖z‖ : ℂ)
  have hn : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz)
  have hQ : z • T = q • A := by
    rw [hEq]
    change z • T = q • ((‖z‖ : ℂ) • T)
    rw [smul_smul, div_mul_cancel₀ _ hn]
  have hEq' : V * σ = (q • U) * σ := by
    have he := congrArg (· * U) (h.trans hQ)
    simpa only [A, Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one] using he
  exact ⟨q, div_ne_zero hz hn, hσu.mul_right_cancel hEq'⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
/-- Once one edge has projectively equal endpoint actions, positivity gives
projective equality along every edge of the graph, including other components. -/
private theorem projective_across_every_edge
    (H : CMatrix M M) (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (σ R : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hσu : IsUnit σ)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hEdge : ∀ i j, H i j ≠ 0 ↔ H (π i) (π j) ≠ 0)
    (hLaw : ∀ i j, H i j ≠ 0 → (H (π i) (π j) / H i j) • (U j * σ * (U i)ᴴ) = R)
    (x y : M) (hxy : H x y ≠ 0) (t : ℂ) (ht : t ≠ 0) (hT : U y = t • U x)
    (i j : M) (hij : H i j ≠ 0) :
    ∃ q : ℂ, q ≠ 0 ∧ U j = q • U i := by
  let r (i j : M) := H (π i) (π j) / H i j
  have hn (i j : M) (h : H i j ≠ 0) : r i j ≠ 0 := div_ne_zero ((hEdge _ _).mp h) h
  have he := (hLaw i j hij).trans (hLaw x y hxy).symm
  change r i j • (U j * σ * (U i)ᴴ) = r x y • (U y * σ * (U x)ᴴ) at he
  rw [hT, Matrix.smul_mul, Matrix.smul_mul, smul_smul] at he
  have he' := congrArg ((r i j)⁻¹ • ·) he
  simp only [smul_smul, inv_mul_cancel₀ (hn _ _ hij), one_smul] at he'
  exact unitary_projective_of_weighted_edge (U i) (U j) _ σ (hU i) (hU j)
    hσ hσu (hσ.mul_mul_conjTranspose_same (U x)) _
    (mul_ne_zero (inv_ne_zero (hn _ _ hij)) (mul_ne_zero (hn _ _ hxy) ht)) he'

/-- A triangle anywhere in the graph enforces one B action up to phase on
each connected component. The conclusion also applies on sparse components. -/
theorem r3_g16_monomial_siteB_uniform_on_components_of_triangle
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0) :
    (∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0) ∧
      ∀ i j, compOf H hH i = compOf H hH j → ∃ z : ℂ, z ≠ 0 ∧ U j = z • U i := by
  obtain ⟨hGraph, R, hLaw⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern
    hSlice g h hg hhG hG16 π U hU hh
  obtain ⟨x, y, z, hxy, hxz, hyz⟩ := hTriangle
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hσu : IsUnit σ := reducedB_isUnit ctx hr
  have hσ : σ.PosSemidef := reducedA_r3_posSemidef ctx.swap.ω
  have hEdge (i j : M) := (hGraph i j).symm
  obtain ⟨t, ht, hT⟩ := projective_of_same_neighbor H π U σ R hσu hU hEdge hLaw y z x hyz hxz
  refine ⟨hGraph, fun i j hc => ?_⟩
  have hp := (compOf_eq_iff H hH i j).mp hc
  clear hc
  induction hp with
  | refl => exact ⟨1, one_ne_zero, by rw [one_smul]⟩
  | @tail j₁ j₂ _ h₂ ih =>
    obtain ⟨q, hq, he⟩ := ih
    obtain ⟨q', hq', he'⟩ := projective_across_every_edge H π U σ R hσ hσu hU
      hEdge hLaw x y hxy t ht hT j₁ j₂ h₂.2
    exact ⟨q' * q, mul_ne_zero hq' hq, by rw [he', he, smul_smul]⟩

omit [DecidableEq B] [Nonempty B] in
private theorem fixed_B_column_of_mixed_word (g h : Gate) (i : M) (c : Qubit)
    (hCol : ∀ a b m, b ≠ c → h (b, m) (a, i) = 0) :
    ∀ (p q : Path) (m : M), q.2 ≠ c →
      (localLiftA g * localLiftB h) (q, m) (p, i) = 0 := by
  intro p q m hq
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨r, k⟩ _
  by_cases hr : q.2 = r.2
  · have hrc : r.2 ≠ c := hr ▸ hq
    rw [HeadlineShadowGQFTExclusion.localLiftB_apply]
    simp [hCol _ _ _ hrc]
  · rcases q with ⟨qa, qb⟩
    rcases r with ⟨ra, rb⟩
    simp [HeadlineShadowGQFTExclusion.localLiftA_apply, hr]

private theorem mixed_word_effect_zero_of_fixed_B
    (ctx : QuantumContext B) (W : CMatrix (Whole M) (Whole M))
    (P O : CMatrix Qubit Qubit) (i j : M) (c : Qubit)
    (hCol : ∀ (p q : Path) (m : M), q.2 ≠ c → W (q, m) (p, i) = 0)
    (hO : ∀ b, O c b = 0) :
    weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) i j = 0 := by
  have hZero (p : Path) (q : Whole M) : (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M))) (p, i) q = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    rintro ⟨r, k⟩ _
    by_cases hr : r.2 = c
    · simp only [Matrix.kroneckerMap_apply, hr, hO, zero_mul, mul_zero]
    · simp [Matrix.conjTranspose_apply, hCol _ _ _ hr]
  have hEntry (p q : Path) :
      (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W) (q, i) (p, j) = 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_eq_zero
    intro x _
    rw [hZero, zero_mul]
  simp [weightedBusEffect, hEntry]

/-- A local-column preimage of a signed edge excludes B splits at all
nonisolated labels. Columns over isolated spectator labels may still split. -/
theorem r3_g16_siteB_no_split_of_local_edge_preimage
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (hSp : IsR3SplitOrLocal h S)
    (x y m n : M) (hxy : x ≠ y) (hEdge : H m n ≠ 0)
    (U V : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hx : ∀ b' k b, h (b', k) (b, x) = if k = m then U b' b else 0)
    (hy : ∀ b' k b, h (b', k) (b, y) = if k = n then V b' b else 0) :
    ∀ i j, H i j ≠ 0 → i ∉ S := by
  obtain ⟨P, κ, hκ, hAt⟩ := g16_pauli_edge_blocks ctx H hH hDiag hNe hKern hSlice g hg hG16
  let W := localLiftA g * localLiftB h
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let R := V * σ * Uᴴ
  have huS (A : CMatrix Qubit Qubit) (hA : Aᴴ * A = 1) : IsUnit A :=
    IsUnit.of_mul_eq_one Aᴴ (mul_eq_one_comm.mp hA)
  have hRu : IsUnit R := ((huS V hV).mul (reducedB_isUnit ctx hr)).mul
    (IsUnit.of_mul_eq_one U hU)
  intro i j hij hi
  obtain ⟨_, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hc0, hc1, _, _⟩ := hSp.2 i hi
  have hCol : ∀ a b k, b ≠ c → h (b, k) (a, i) = 0 := by
    intro a b k hb
    fin_cases a
    · simp [hc0, hb]
    · simp [hc1, hb]
  let d : Qubit := 1 - c
  have hdc : d ≠ c := by
    fin_cases c <;> decide
  obtain ⟨b, hb⟩ : ∃ b, R b d ≠ 0 := by
    by_contra hn
    push_neg at hn
    obtain ⟨R', hR'⟩ := hRu
    have hOne := congrFun (congrFun R'.inv_mul d) d
    change (R'⁻¹.val * R'.val) d d = (1 : CMatrix Qubit Qubit) d d at hOne
    rw [hR', Matrix.mul_apply, Matrix.one_apply_eq] at hOne
    simp [hn] at hOne
  let O : CMatrix Qubit Qubit := Matrix.single d b 1
  have hO (a : Qubit) : O c a = 0 := by simp [O, hdc]
  have hnij : i ≠ j := fun he => hij (he ▸ hDiag i)
  obtain ⟨e, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W
    (ctx.hG_mul _ hg _ hhG) (P ⊗ₖ O)
  let F := weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W)
  change F = Matrix.diagonal e + t • H at ht
  have he := congrFun (congrFun ht i) j
  have hZ : F i j = 0 := mixed_word_effect_zero_of_fixed_B ctx W P O i j c
    (fixed_B_column_of_mixed_word g h i c hCol) hO
  have ht0 : t = 0 := by
    rw [hZ] at he
    exact (mul_eq_zero.mp (by simpa [Matrix.diagonal_apply_ne _ hnij, smul_eq_mul] using he.symm)).resolve_right hij
  let π (a : M) := if a = x then m else n
  let L (a : M) := if a = x then U else V
  have hx' : ∀ b' k b, h (b', k) (b, x) = if k = π x then L x b' b else 0 := by
    simpa [π, L] using hx
  have hy' : ∀ b' k b, h (b', k) (b, y) = if k = π y then L y b' b else 0 := by
    simpa [π, L, Ne.symm hxy] using hy
  have hAt' (a b : Qubit) :
      (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, π x) (b, π y) =
        (1 : CMatrix Qubit Qubit) a b * (κ * H m n) := by
    simpa [π, Ne.symm hxy] using hAt m n hEdge a b
  have hNonzero := monomial_effect_at_edge ctx g h π L P O x y _ hx' hy' hAt'
  change F x y = _ at hNonzero
  have hTrace : Matrix.trace (R * O) = R b d := by
    rw [Matrix.trace_mul_comm, show O = Matrix.single d b 1 from rfl, Matrix.trace_single_mul, one_smul]
  have hFinal : F x y = R b d * (κ * H m n) := by
    rw [hNonzero]
    simpa [L, Ne.symm hxy, R, σ] using congrArg (· * (κ * H m n)) hTrace
  rw [ht, ht0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hxy] at hFinal
  exact mul_ne_zero hb (mul_ne_zero hκ hEdge) hFinal.symm

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem graph_reach_of_edge_permutation (H : CMatrix M M) (π : M ≃ M)
    (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0) :
    ∀ i j, graphReach H i j → graphReach H (π i) (π j) := by
  intro i j hp
  induction hp with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    exact Relation.ReflTransGen.tail ih ⟨π.injective.ne h.1, (hGraph _ _).mpr h.2⟩

omit [DecidableEq B] [Nonempty B] in
private theorem compSet_map_edge_permutation (H : CMatrix M M) (hH : H.IsHermitian)
    (π : M ≃ M) (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (i : M) :
    (compSet H hH (compOf H hH i)).map π.toEmbedding = compSet H hH (compOf H hH (π i)) := by
  have hInv (x y : M) : H (π.symm x) (π.symm y) ≠ 0 ↔ H x y ≠ 0 := by
    simpa only [Equiv.apply_symm_apply] using (hGraph (π.symm x) (π.symm y)).symm
  ext j
  simp only [Finset.mem_map_equiv, compSet, Finset.mem_filter, Finset.mem_univ, true_and, compOf_eq_iff]
  exact ⟨fun h => by
      simpa only [Equiv.apply_symm_apply] using graph_reach_of_edge_permutation H π hGraph _ _ h,
    fun h => by
      simpa only [Equiv.symm_apply_apply] using graph_reach_of_edge_permutation H π.symm hInv _ _ h⟩

private theorem triangle_component_factor_routes
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (good : ℕ → Prop)
    (hMoveA : ∀ a, LocalLetter.siteA a ∈ word → ∀ c : GraphComp H hH,
      good (compSet H hH c).card →
      ∃ c' : GraphComp H hH, good (compSet H hH c').card ∧
        a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c')) :
    ∀ c : GraphComp H hH, good (compSet H hH c).card →
      SiteBFactorRoute word (compSet H hH c) := by
  have hRoute (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l ∈ word) :
      ∀ c : GraphComp H hH, good (compSet H hH c).card → SiteBFactorRoute w (compSet H hH c) := by
    induction w with
    | nil => exact fun c _ => .nil (compSet H hH c)
    | cons l w ih =>
      have hTail := ih (fun l hl => hw l (List.mem_cons_of_mem _ hl))
      have hl := hw l (List.mem_cons_self ..)
      intro c hc
      cases l with
      | siteA a =>
        have ha : localLiftA a ∈ ctx.G := hWord _ hl
        obtain ⟨c', hGood', hc'⟩ := hMoveA a hl c hc
        exact SiteBFactorRoute.siteA_of_projector_transport a
          (localLiftA_unitary_left a (ctx.hG_unit _ ha).1) w _ _ hc' (hTail c' hGood')
      | siteB h =>
        have hh : localLiftB h ∈ ctx.G := hWord _ hl
        have hhU := localLiftA_unitary_left h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).1
        obtain ⟨π, U, hU, hCols⟩ := monomial_columns_of_empty_split h hhU (hMonoB h hl)
        obtain ⟨hGraph, hUniform⟩ := r3_g16_monomial_siteB_uniform_on_components_of_triangle
          ctx H hH hDiag hNe hKern hSlice hr g h hg hh hG16 π U hU hCols hTriangle
        obtain ⟨i₀, hi₀⟩ := compSet_nonempty H hH c
        let c' := compOf H hH (π i₀)
        have hSame (i : M) (hi : i ∈ compSet H hH c) : compOf H hH i₀ = compOf H hH i :=
          (Finset.mem_filter.mp hi₀).2.trans (Finset.mem_filter.mp hi).2.symm
        have hSet := compSet_map_edge_permutation H hH π hGraph i₀
        rw [show compOf H hH i₀ = c from (Finset.mem_filter.mp hi₀).2] at hSet
        have hImage (i : M) (hi : i ∈ compSet H hH c) : π i ∈ compSet H hH c' := by
          rw [← hSet, Finset.mem_map_equiv]
          simpa using hi
        have hGood' : good (compSet H hH c').card := by
          rw [← hSet, Finset.card_map]
          exact hc
        have hSc (i : M) (hi : i ∈ compSet H hH c) := hUniform i₀ i (hSame i hi)
        let φ (i : M) : ℂ := if hi : i ∈ compSet H hH c then (hSc i hi).choose else 1
        apply SiteBFactorRoute.siteB_of_uniform_columns h w _ _ π φ (U i₀) hImage _ (hTail c' hGood')
        intro i hi j a b
        rw [hCols, (hSc i hi).choose_spec.2]
        by_cases he : j = π i
        · simp [he, φ, hi, mul_comm]
        · simp [he]
  exact hRoute word (fun _ h => h)

/-- For component-transporting A letters, the signed probe closes the B steps of
the full-word factor route as soon as the graph has a triangle. Disconnected
graphs and sparse reached components are allowed. -/
theorem r3_ge3_g16A_full_word_ppt_of_triangle_and_A_component_transport
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (hMoveA : ∀ a, LocalLetter.siteA a ∈ word → ∀ c : GraphComp H hH,
      ∃ c' : GraphComp H hH,
        a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c'))
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hRoute := triangle_component_factor_routes ctx H hH hDiag hNe hKern hSlice hr
    g hg hG16 hTriangle word hWord hMonoB (fun _ => True)
    (fun a ha c _ => by obtain ⟨d, h⟩ := hMoveA a ha c; exact ⟨d, trivial, h⟩)
  exact r3_full_word_ppt_of_component_factor_routes ctx H hH hKern word hWord
    (fun c => Or.inl (hRoute c trivial)) ρ hρ

/-- On a graph with a triangle, the tilted classification supplies all B
steps. Arbitrary-depth PPT follows if the A letters transport whole components. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_triangle_and_A_component_transport
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (lamB : ℝ) (hlo : -1 < lamB) (hhi : lamB < 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMoveA : ∀ a, LocalLetter.siteA a ∈ word → ∀ c : GraphComp H hH,
      ∃ c' : GraphComp H hH,
        a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
          (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c'))
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c₀ hGe3 hr
    hSliceA lamB hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨g, hg, hG16⟩
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  apply r3_ge3_g16A_full_word_ppt_of_triangle_and_A_component_transport
    ctx H hH hDiag hNe hKern hSliceA hrB g hg hG16 hTriangle word hWord _ hMoveA ρ hρ
  intro h hh
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c₀ hGe3 hrB lamB
    hlo.le hhi hlo.ne' hSliceB h ((liftA_mem_swap_iff ctx h).mpr (hWord _ hh))

private theorem edge_square_root
    (σ R U V : CMatrix Qubit Qubit) (hσ : σ.PosSemidef)
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (r : ℂ) (hR : r • (V * σ * Uᴴ) = R) :
    ((‖r‖ : ℂ) • (U * σ * Uᴴ)) ^ 2 = Rᴴ * R := by
  have hNorm : star r * r = ((‖r‖ : ℂ) * (‖r‖ : ℂ)) := by
    rw [mul_comm (star r), Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      pow_two, Complex.ofReal_mul]
  rw [← hR, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hσ.isHermitian.eq, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hNorm, pow_two, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  congr 1
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Uᴴ U, hU, Matrix.one_mul, ← Matrix.mul_assoc Vᴴ V, hV,
    Matrix.one_mul]

private theorem trace_unitary_conjugate
    (σ U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    (U * σ * Uᴴ).trace = σ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc Uᴴ, hU, Matrix.one_mul]

set_option maxHeartbeats 700000 in
omit [DecidableEq B] [Nonempty B] in
private theorem monomial_signed_edge_normal_form
    (H : CMatrix M M) (hH : H.IsHermitian) (hNe : H ≠ 0)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit) (hU : ∀ i, (U i)ᴴ * U i = 1)
    (σ R : CMatrix Qubit Qubit) (hσ : σ.PosSemidef) (hσu : IsUnit σ)
    (hTr : σ.trace = 1)
    (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (hLaw : ∀ i j, H i j ≠ 0 →
      (H (π i) (π j) / H i j) • (U j * σ * (U i)ᴴ) = R) :
    (∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) ∧
    ∃ (S D : CMatrix Qubit Qubit), S.PosSemidef ∧ D.IsHermitian ∧ D * D = 1 ∧
      D * S = S * D ∧ ∀ i j, H i j ≠ 0 →
        U i * σ * (U i)ᴴ = S ∧ (H (π i) (π j) / H i j) • U j = D * U i := by
  obtain ⟨s, t, hst⟩ : ∃ i j, H i j ≠ 0 := by
    by_contra h
    push_neg at h
    exact hNe (Matrix.ext h)
  let r (i j : M) := H (π i) (π j) / H i j
  let A (i : M) := U i * σ * (U i)ᴴ
  let S := A s
  have hA (i : M) : (A i).PosSemidef := hσ.mul_mul_conjTranspose_same _
  have hΛ (i j : M) : ((‖r i j‖ : ℂ) • A i).PosSemidef := by
    change (‖r i j‖ • A i).PosSemidef
    exact (hA i).smul (norm_nonneg _)
  have hSquare (i j : M) (hij : H i j ≠ 0) :
      ((‖r i j‖ : ℂ) • A i) ^ 2 = Rᴴ * R :=
    edge_square_root σ R (U i) (U j) hσ (hU i) (hU j) (r i j) (hLaw i j hij)
  have hScale (i j : M) (hij : H i j ≠ 0) :
      (‖r i j‖ : ℂ) • A i = (‖r s t‖ : ℂ) • S :=
    (CFC.sq_eq_sq_iff _ _ (hΛ i j).nonneg (hΛ s t).nonneg).mp
      ((hSquare i j hij).trans (hSquare s t hst).symm)
  have hNorm (i j : M) (hij : H i j ≠ 0) : ‖r i j‖ = ‖r s t‖ := by
    apply Complex.ofReal_injective
    have h := congrArg Matrix.trace (hScale i j hij)
    simpa only [Matrix.trace_smul, A, S, trace_unitary_conjugate σ _ (hU _), hTr,
      smul_eq_mul, mul_one] using h
  have hMagnitudes (i j : M) : ‖H (π i) (π j)‖ = ‖r s t‖ * ‖H i j‖ := by
    by_cases hij : H i j = 0
    · have he : H (π i) (π j) = 0 := by
        by_contra hne
        exact (hGraph i j).mp hne hij
      simp [hij, he]
    · rw [← hNorm i j hij]
      dsimp only [r]
      rw [norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.mpr hij)]
  let total : ℝ := ∑ p : M × M, ‖H p.1 p.2‖
  have hTotal : total ≠ 0 := by
    have hle : ‖H s t‖ ≤ total :=
      Finset.single_le_sum (fun p _ => norm_nonneg (H p.1 p.2)) (Finset.mem_univ (s, t))
    exact ne_of_gt ((norm_pos_iff.mpr hst).trans_le hle)
  have hTotalEq : total = ‖r s t‖ * total := by
    calc
      total = ∑ p : M × M, ‖H (π p.1) (π p.2)‖ := by
        symm
        exact Equiv.sum_comp (Equiv.prodCongr π π) (fun p : M × M => ‖H p.1 p.2‖)
      _ = ‖r s t‖ * total := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => hMagnitudes p.1 p.2
  have hOne : ‖r s t‖ = 1 :=
    mul_right_cancel₀ hTotal (hTotalEq.symm.trans (one_mul total).symm)
  have hNormOne (i j : M) (hij : H i j ≠ 0) : ‖r i j‖ = 1 :=
    (hNorm i j hij).trans hOne
  have hCommon (i j : M) (hij : H i j ≠ 0) : A i = S := by
    simpa only [hNormOne i j hij, hOne, Complex.ofReal_one, one_smul] using hScale i j hij
  have hReverse (i j : M) : H j i = star (H i j) := by
    simpa only [Matrix.conjTranspose_apply] using (congrFun (congrFun hH.eq j) i).symm
  have hsUnit (i : M) : IsUnit (U i) :=
    IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp (hU i))
  have hSu : IsUnit S := ((hsUnit s).mul hσu).mul (IsUnit.of_mul_eq_one _ (hU s))
  obtain ⟨Su, huEq⟩ := hSu
  let Q : CMatrix Qubit Qubit := ↑(Su⁻¹)
  have hSQ : S * Q = 1 := by
    rw [← huEq]
    exact Su.mul_inv
  let D := R * Q
  have hEdge (i j : M) (hij : H i j ≠ 0) :
      D = (r i j) • (U j * (U i)ᴴ) := by
    have hprod : ((r i j) • (U j * (U i)ᴴ)) * S = R := by
      rw [← hCommon i j hij, Matrix.smul_mul]
      simp only [A, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (U i)ᴴ, hU, Matrix.one_mul]
      simpa only [Matrix.mul_assoc] using hLaw i j hij
    change R * Q = _
    rw [← hprod, Matrix.mul_assoc, hSQ, Matrix.mul_one]
  have hHerm : D.IsHermitian := by
    have hts : H t s ≠ 0 := by rw [hReverse]; exact star_ne_zero.mpr hst
    have hrs : star (r s t) = r t s := by
      simp only [r, star_div₀, ← hReverse]
    calc
      Dᴴ = (r t s) • (U s * (U t)ᴴ) := by
        rw [hEdge s t hst, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, hrs]
      _ = D := (hEdge t s hts).symm
  have hDsq : D * D = 1 := by
    have hstar : star (r s t) * r s t = 1 := by
      rw [mul_comm (star (r s t)), Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, hOne, one_pow, Complex.ofReal_one]
    calc
      D * D = Dᴴ * D := by rw [hHerm.eq]
      _ = 1 := by
        rw [hEdge s t hst, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hstar, one_smul]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (U t)ᴴ, hU, Matrix.one_mul, mul_eq_one_comm.mp (hU s)]
  have hRel (i j : M) (hij : H i j ≠ 0) :
      (r i j) • U j = D * U i := by
    rw [hEdge i j hij, Matrix.smul_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
  have hComm : D * S = S * D := by
    have hform : D * S * Dᴴ = S := by
      have hts : H t s ≠ 0 := by rw [hReverse]; exact star_ne_zero.mpr hst
      have ht := hCommon t s hts
      have hRe : (r s t) * star (r s t) = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hOne,
          one_pow, Complex.ofReal_one]
      calc
        _ = (D * U s) * σ * (D * U s)ᴴ := by
          simp only [S, A, Matrix.conjTranspose_mul, Matrix.mul_assoc]
        _ = S := by
          rw [← hRel s t hst, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.smul_mul,
            Matrix.mul_smul, smul_smul, hRe, one_smul]
          exact ht
    rw [hHerm.eq] at hform
    have h := congrArg (· * D) hform
    simpa only [Matrix.mul_assoc, hDsq, Matrix.mul_one] using h
  exact ⟨fun i j => by rw [hMagnitudes, hOne, one_mul], S, D, hA s, hHerm, hDsq,
    hComm, fun i j hij => ⟨hCommon i j hij, hRel i j hij⟩⟩

/-- The signed edge law determines the modulus of each transported edge, a
common output B marginal, and one Hermitian involution relating the endpoint
actions on every ordered edge. -/
theorem r3_g16_monomial_siteB_signed_edge_transport
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0) :
    (∀ i j, ‖H (π i) (π j)‖ = ‖H i j‖) ∧
    ∃ (S D : CMatrix Qubit Qubit), S.PosSemidef ∧ D.IsHermitian ∧ D * D = 1 ∧
      D * S = S * D ∧ ∀ i j, H i j ≠ 0 →
        U i * reducedA_r3 ctx.swap.ω.matrix * (U i)ᴴ = S ∧
          (H (π i) (π j) / H i j) • U j = D * U i := by
  obtain ⟨hGraph, R, hLaw⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern
    hSlice g h hg hhG hG16 π U hU hh
  exact monomial_signed_edge_normal_form H hH hNe π U hU _ R
    (reducedA_r3_posSemidef ctx.swap.ω) (reducedB_isUnit ctx hr)
    (reducedA_r3_trace_one ctx.swap.ω) hGraph hLaw

omit [Nonempty B] in
private theorem split_or_local_column_overlap
    (a : Gate) (S : Set M) (hS : IsR3SplitOrLocal a S) (hAr : a * aᴴ = 1) (i : M) :
    ∃ j : M, ∀ k m (x y b d : Qubit), k ≠ i → k ≠ j →
      a (x, m) (b, i) * a (y, m) (d, k) = 0 := by
  have hSat := r3_3B2_g_row_sat a hAr S hS
  by_cases hi : i ∈ S
  · obtain ⟨j, c, m₀, m₁, f₀, f₁, p₀, p₁, hji, _, hm, hf₀, hf₁, hp₀, hp₁, _,
      h0, h1, h0', h1'⟩ := hS.2 i hi
    refine ⟨j, fun k m x y b d hki hkj => ?_⟩
    by_cases h : m = m₀ ∨ m = m₁
    · rw [hSat.2 i hi j c m₀ m₁ f₀ f₁ p₀ p₁ hji hm hf₀ hf₁ hp₀ hp₁ h0 h1 h0' h1'
        y d m k h hki hkj, mul_zero]
    · have hm₀ : m ≠ m₀ := fun he => h (.inl he)
      have hm₁ : m ≠ m₁ := fun he => h (.inr he)
      fin_cases b
      · simp [h0, hm₀]
      · simp [h1, hm₁]
  · obtain ⟨m₀, U, _, hUr, hCols⟩ := hS.1 i hi
    refine ⟨i, fun k m x y b d hki _ => ?_⟩
    by_cases hm : m = m₀
    · subst m
      rw [hSat.1 i hi m₀ U hUr hCols y d k hki, mul_zero]
    · simp [hCols, hm]

omit [Nonempty B] in
private theorem split_or_local_Z_bus_diagonal
    (a : Gate) (S : Set M) (hS : IsR3SplitOrLocal a S)
    (hAl : aᴴ * a = 1) (hAr : a * aᴴ = 1) :
    ∀ (i j : M), i ≠ j → ∀ x y : Qubit,
      (aᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * a) (x, i) (y, j) = 0 := by
  intro i j hij x y
  rw [Matrix.mul_assoc, diag_pauliZ_tensor_one, Matrix.mul_apply]
  simp only [Matrix.diagonal_mul, Matrix.conjTranspose_apply]
  by_cases hj : j ∈ S
  · obtain ⟨_, c, m₀, m₁, f₀, f₁, _, _, _, _, _, _, _, _, _, _, h0, h1, _, _⟩ :=
      hS.2 j hj
    have hTerm (p : Qubit × M) :
        star (a p (x, i)) * (pauliZ p.1 p.1 * a p (y, j)) =
          pauliZ c c * (star (a p (x, i)) * a p (y, j)) := by
      rcases p with ⟨b, m⟩
      by_cases hb : b = c
      · subst b
        ring
      · have h0' : a (b, m) (y, j) = 0 := by
          fin_cases y
          · simp [h0, hb]
          · simp [h1, hb]
        simp [h0']
    simp_rw [hTerm, ← Finset.mul_sum, ← Matrix.conjTranspose_apply, ← Matrix.mul_apply, hAl]
    rw [Matrix.one_apply_ne (fun e => hij (congrArg Prod.snd e)), mul_zero]
  · obtain ⟨m, U, _, hUr, hCols⟩ := hS.1 j hj
    have hSat := (r3_3B2_g_row_sat a hAr S hS).1 j hj m U hUr hCols
    refine Finset.sum_eq_zero ?_
    rintro ⟨b, k⟩ _
    by_cases hk : k = m
    · subst k
      rw [hSat b x i hij, star_zero, zero_mul]
    · simp [hCols, hk]

omit [Nonempty B] in
private theorem conjugate_bus_diagonal_by_split_or_local
    (b : Gate) (S : Set M) (hS : IsR3SplitOrLocal b S) (hBr : b * bᴴ = 1)
    (D : Gate) (hD : ∀ i j : M, i ≠ j → ∀ x y : Qubit, D (x, i) (y, j) = 0) (i : M) :
    ∃ mate : M, ∀ j : M, j ≠ i → j ≠ mate → ∀ x y : Qubit,
      (bᴴ * D * b) (x, i) (y, j) = 0 := by
  obtain ⟨mate, hMate⟩ := split_or_local_column_overlap b S hS hBr i
  refine ⟨mate, fun j hji hjm x y => ?_⟩
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  rintro ⟨p, m⟩ _
  rw [Matrix.mul_apply, Finset.sum_mul]
  apply Finset.sum_eq_zero
  rintro ⟨q, n⟩ _
  by_cases hm : n = m
  · subst n
    have hP := mul_eq_zero.mp (hMate j m q p x y hji hjm)
    rcases hP with h | h <;> simp [Matrix.conjTranspose_apply, h]
  · rw [hD n m hm q p, mul_zero, zero_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem reverse_edge_of_hermitian (H : CMatrix M M) (hH : H.IsHermitian)
    {i j : M} (hij : H i j ≠ 0) : H j i ≠ 0 := by
  have h := congrFun (congrFun hH.eq j) i
  change star (H i j) = H j i at h
  rw [← h]
  exact star_ne_zero.mpr hij

omit [Nonempty B] in
private theorem exists_two_neighbors_in_large_component
    (H : CMatrix M M) (hH : H.IsHermitian)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) :
    ∃ i ∈ compSet H hH c, ∃ j k : M, i ≠ j ∧ i ≠ k ∧ j ≠ k ∧ H i j ≠ 0 ∧ H i k ≠ 0 := by
  by_contra hn
  push_neg at hn
  have hneigh (i : M) (hi : i ∈ compSet H hH c)
      (j k : M) (hij : i ≠ j) (hik : i ≠ k) (he₁ : H i j ≠ 0) (he₂ : H i k ≠ 0) :
      j = k := by
    by_contra hne
    exact he₂ (hn i hi j k hij hik hne he₁)
  obtain ⟨i, hi, x, hx, hix⟩ := Finset.one_lt_card.mp (by omega : 1 < (compSet H hH c).card)
  have hiC := (Finset.mem_filter.mp hi).2
  have hxC := (Finset.mem_filter.mp hx).2
  have hPath := (compOf_eq_iff H hH i x).mp (hiC.trans hxC.symm)
  have hStart : ∃ j, i ≠ j ∧ H i j ≠ 0 := by
    cases hPath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hix rfl).elim
    | @head u v hv _ _ => exact ⟨v, hv⟩
  obtain ⟨j, hij, he⟩ := hStart
  have hjC := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, he⟩)
  have hj : j ∈ compSet H hH c := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjC.symm.trans hiC⟩
  have hsub : compSet H hH c ⊆ {i, j} := by
    intro z hz
    have hIC := hiC.trans (Finset.mem_filter.mp hz).2.symm
    have hReach := (compOf_eq_iff H hH i z).mp hIC
    clear hz hIC
    induction hReach with
    | refl => simp
    | @tail y z _ hy ih =>
      rcases Finset.mem_insert.mp ih with rfl | hyj
      · have hEq := hneigh _ hi j z hij hy.1 he hy.2
        simp [← hEq]
      · have hyj' : y = j := Finset.mem_singleton.mp hyj
        subst y
        have hEq := hneigh j hj i z hij.symm hy.1 (reverse_edge_of_hermitian H hH he) hy.2
        simp [← hEq]
  have hc' := Finset.card_le_card hsub
  rw [Finset.card_pair hij] at hc'
  omega

/-- A product of two admitted split-or-local A matrices cannot be G16. Its
conjugated Z observable has off-diagonal mediator blocks only on split pairs. -/
theorem r3_ge3_splitOrLocal_product_excludes_g16
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (a b : Gate) (ha : localLiftA a ∈ ctx.G) (hb : localLiftA b ∈ ctx.G)
    (haS : ∃ S : Set M, IsR3SplitOrLocal a S) (hbS : ∃ S : Set M, IsR3SplitOrLocal b S)
    (hab : localLiftA (a * b) ∈ ctx.G) :
    ¬ IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * b) hab).1 := by
  intro hG16
  obtain ⟨S, hS⟩ := haS
  obtain ⟨T, hT⟩ := hbS
  let Z := pauliZ ⊗ₖ (1 : CMatrix M M)
  let D := aᴴ * Z * a
  have hD := split_or_local_Z_bus_diagonal a S hS
    (localLiftA_unitary_left a (ctx.hG_unit _ ha).1)
    (localLiftA_unitary_right a (ctx.hG_unit _ ha).2)
  obtain ⟨i, hi, j, k, hij, hik, hjk, hHj, hHk⟩ := exists_two_neighbors_in_large_component H hH c hc
  obtain ⟨mate, hMate⟩ := conjugate_bus_diagonal_by_split_or_local b T hT
    (localLiftA_unitary_right b (ctx.hG_unit _ hb).2) D hD i
  obtain ⟨_, _, z, _, e, _, _, _, hz, _, _, he, _, _, _, _, _, _, _, _, hSign, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc (a * b) hab hG16
  have hiC := (Finset.mem_filter.mp hi).2
  have hMate' (j₁ : M) (hne : i ≠ j₁) (hHj₁ : H i j₁ ≠ 0) : j₁ = mate := by
    by_contra hj₁
    have hjC := ((compOf_eq_iff H hH i j₁).mpr (Relation.ReflTransGen.single ⟨hne, hHj₁⟩)).symm.trans hiC
    have hVal := congrFun (congrFun hSign (0, i)) (0, j₁)
    have hEq :
        (a * b)ᴴ * Z * (a * b) = bᴴ * D * b := by
      simp only [D, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [hEq] at hVal
    have hProj :
        ((1 : CMatrix Qubit Qubit) ⊗ₖ (Matrix.diagonal (fun m => if compOf H hH m = c then (1 : ℂ) else 0))) =
          Matrix.diagonal (fun p : Qubit × M => if compOf H hH p.2 = c then (1 : ℂ) else 0) := by
      ext ⟨x, m⟩ ⟨y, n⟩
      by_cases hxy : x = y <;> by_cases hmn : m = n <;>
        simp [Matrix.kroneckerMap_apply, hxy, hmn]
    rw [hProj, Matrix.mul_diagonal, if_pos hjC, mul_one, hMate j₁ hne.symm hj₁ 0 0] at hVal
    have he0 : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by rcases he with h | h <;> simp [h])
    have hz0 : ((z / 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (div_ne_zero hz two_ne_zero)
    exact mul_ne_zero he0 (mul_ne_zero hz0 hHj₁)
      (by simpa [Matrix.kroneckerMap_apply, hiC, hjC, smul_eq_mul] using hVal.symm)
  exact hjk ((hMate' j hij hHj).trans (hMate' k hik hHk).symm)

omit [Fintype B] [Nonempty B] in
private theorem kronecker_support_diagonal (T : Finset M) :
    ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T) =
      Matrix.diagonal (fun p : Qubit × M => if p.2 ∈ T then (1 : ℂ) else 0) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  by_cases hab : a = b <;> by_cases hij : i = j <;>
    simp [mediatorSupportProj, Matrix.kroneckerMap_apply, hab, hij]

private theorem g16_forward_sign
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1) :
    let P := mediatorSupportProj (compSet H hH c)
    ∃ κ : ℂ, κ ≠ 0 ∧
      (pauliZ ⊗ₖ (1 : CMatrix M M)) * g * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) =
        κ • (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ (P * H * P))) := by
  obtain ⟨_, _, z, _, e, _, _, _, hz, _, _, he, _, _, _, _, _, _, _, _, hSign, _⟩ :=
    r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc g hg hG16
  let P := mediatorSupportProj (compSet H hH c)
  let κ := (e : ℂ) * ((z / 2 : ℝ) : ℂ)
  have hp (i : M) : i ∈ compSet H hH c ↔ compOf H hH i = c := by simp [compSet]
  have hMat :
      (fun i j : M => if compOf H hH i = c ∧ compOf H hH j = c then
        ((z / 2 : ℝ) : ℂ) * H i j else 0) = ((z / 2 : ℝ) : ℂ) • (P * H * P) := by
    ext i j
    by_cases hi : compOf H hH i = c <;> by_cases hj : compOf H hH j = c <;>
      simp [P, hp, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal, hi, hj]
  have hSign' :
      (gᴴ * (pauliZ ⊗ₖ (1 : CMatrix M M)) * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) =
        κ • ((1 : CMatrix Qubit Qubit) ⊗ₖ (P * H * P)) := by
    rw [hMat] at hSign
    simpa only [P, mediatorSupportProj, hp, Matrix.kronecker_smul, smul_smul, κ] using hSign
  have h := congrArg (g * ·) hSign'
  refine ⟨κ, mul_ne_zero (Complex.ofReal_ne_zero.mpr (by rcases he with h | h <;> simp [h]))
    (Complex.ofReal_ne_zero.mpr (div_ne_zero hz two_ne_zero)), ?_⟩
  simpa only [← Matrix.mul_assoc, localLiftA_unitary_right g (ctx.hG_unit _ hg).2,
    Matrix.one_mul, Matrix.mul_smul] using h

/-- An admitted split-or-local A letter carries a G16 image to another coordinate
image of the same large component. The image can be a union of components, and
the letter acts by local columns on the entire image. -/
theorem r3_ge3_splitOrLocal_siteA_transports_g16_image
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (g a : Gate) (hg : localLiftA g ∈ ctx.G) (ha : localLiftA a ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (haS : IsR3SplitOrLocal a S)
    (T : Finset M)
    (hT : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * gᴴ =
      (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T) :
    (∀ i ∈ T, i ∉ S) ∧ ∃ T' : Finset M,
      T'.card = 4 ∧ (∀ m ∈ T', ∃ n ∈ T', H m n ≠ 0) ∧
      (∀ m ∈ T', ∀ n, n ∉ T' → H m n = 0) ∧
      a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T) * aᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T' := by
  have hAu := localLiftA_unitary_left a (ctx.hG_unit _ ha).1
  have hAv := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
  have hag : localLiftA (a * g) ∈ ctx.G := by
    rw [← HeadlineShadowGQFTExclusion.localLiftA_mul]
    exact ctx.hG_mul _ ha _ hg
  have hagG16 : IsR3G16Gate
      (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice (a * g) hag).1 := by
    rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc (a * g) hag with hD | hG
    · have haAdj : localLiftA aᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ ha
      have hBack : aᴴ * (a * g) = g := by rw [← Matrix.mul_assoc, hAu, Matrix.one_mul]
      have hG' : localLiftA (aᴴ * (a * g)) ∈ ctx.G := by rw [hBack]; exact hg
      have hTransfer (v : Gate) (hv : localLiftA v ∈ ctx.G) (he : v = g) :
          IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice v hv).1 := by
        subst v
        exact hG16
      have hG16' := hTransfer _ hG' hBack
      exact (r3_ge3_splitOrLocal_product_excludes_g16 ctx H hH hDiag hNe hKern hSlice hr c hc
        aᴴ (a * g) haAdj hag (isR3SplitOrLocal_conjTranspose a S haS hAv)
        ⟨_, (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc (a * g) hag
          (fun v => (hD v).1) (fun v => (hD v).2)).1⟩ hG' hG16').elim
    · exact hG
  let P := mediatorSupportProj (compSet H hH c)
  let P' := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj T
  let K := (1 : CMatrix Qubit Qubit) ⊗ₖ (P * H * P)
  let Z := pauliZ ⊗ₖ (1 : CMatrix M M)
  obtain ⟨κ, hκ, hSign⟩ := g16_forward_sign ctx H hH hDiag hNe hKern hSlice hr c hc g hg hG16
  obtain ⟨τ, hτ, hSign'⟩ := g16_forward_sign ctx H hH hDiag hNe hKern hSlice hr c hc
    (a * g) hag hagG16
  have hT' : g * ((1 : CMatrix Qubit Qubit) ⊗ₖ P) * gᴴ = P' := hT
  have h1 : Z * P' = κ • (g * K * gᴴ) := by
    have h := congrArg (· * gᴴ) hSign
    rw [← hT']
    simpa only [Z, P, K, Matrix.smul_mul, Matrix.mul_assoc] using h
  have h2 : Z * a * P' = τ • (a * (g * K * gᴴ)) := by
    have h := congrArg (· * gᴴ) hSign'
    change (Z * (a * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) * gᴴ =
      (τ • ((a * g) * K)) * gᴴ at h
    rw [Matrix.smul_mul] at h
    calc
      _ = (Z * (a * g) * ((1 : CMatrix Qubit Qubit) ⊗ₖ P)) * gᴴ := by
        rw [← hT']
        simp only [Matrix.mul_assoc]
      _ = _ := by simpa only [Matrix.mul_assoc] using h
  have hInter : Z * (a * P') = (τ / κ) • (a * (Z * P')) := by
    rw [← Matrix.mul_assoc Z, h2, h1, Matrix.mul_smul, smul_smul,
      div_mul_cancel₀ _ hκ]
  refine ⟨?_, ?_⟩
  · intro i hi hiS
    obtain ⟨_, d, m₀, m₁, f₀, f₁, _, _, _, _, _, hf₀, hf₁, _, _, _, hCol₀, hCol₁, _, _⟩ :=
      haS.2 i hiS
    have hf₀' : f₀ ≠ 0 := fun h => by simp [h] at hf₀
    have hf₁' : f₁ ≠ 0 := fun h => by simp [h] at hf₁
    have hEntry (b : Qubit) (m : M) :
        pauliZ d d * a (d, m) (b, i) = (τ / κ) * (a (d, m) (b, i) * pauliZ b b) := by
      have h := congrFun (congrFun hInter (d, m)) (b, i)
      simpa only [Z, P', diag_pauliZ_tensor_one, kronecker_support_diagonal,
        Matrix.diagonal_mul_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul, if_pos hi, mul_one,
        Matrix.smul_apply, smul_eq_mul] using h
    have e₀ := hEntry 0 m₀
    have e₁ := hEntry 1 m₁
    simp only [hCol₀, hCol₁, and_self, ite_true] at e₀ e₁
    have he₀ : pauliZ d d = τ / κ :=
      mul_right_cancel₀ hf₀' (by simpa [pauliZ] using e₀)
    have he₁ : pauliZ d d = -(τ / κ) :=
      mul_right_cancel₀ hf₁' (by simpa [pauliZ, mul_neg, neg_mul] using e₁)
    exact div_ne_zero hτ hκ (by linear_combination (he₁ - he₀) / 2)
  · obtain ⟨_, _, _, _, _, _, T', _, _, _, _, _, _, hCard, hNoniso, hClosed, _, _, hMove, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice c hc (a * g) hag hagG16
    refine ⟨T', hCard, hNoniso, hClosed, ?_⟩
    have he : (Matrix.diagonal (fun i => if compOf H hH i = c then (1 : ℂ) else 0)) = P := by
      simp [P, mediatorSupportProj, compSet]
    rw [he] at hMove
    rw [← hT]
    simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hMove

omit [DecidableEq B] [Nonempty B] in
private theorem component_of_closed_four_set
    (H : CMatrix M M) (hH : H.IsHermitian)
    (hCard : ∀ c : GraphComp H hH, (compSet H hH c).card = 4)
    (T : Finset M) (hT : T.card = 4)
    (hClosed : ∀ m ∈ T, ∀ n, n ∉ T → H m n = 0) :
    ∃ c : GraphComp H hH, T = compSet H hH c := by
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  refine ⟨compOf H hH i, ?_⟩
  have hSub : compSet H hH (compOf H hH i) ⊆ T := by
    intro j hj
    have hp := (compOf_eq_iff H hH i j).mp (Finset.mem_filter.mp hj).2.symm
    clear hj
    induction hp with
    | refl => exact hi
    | tail _ h ih => exact by_contra fun hn => h.2 (hClosed _ ih _ hn)
  exact (Finset.eq_of_subset_of_card_le hSub (by rw [hCard, hT])).symm

section LargeComponentTransport

variable (ctx : QuantumContext B)
variable (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
variable (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
variable (hKern : ∀ X : CMatrix (Qubit × B) (Qubit × B), InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
  (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
variable (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
  Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
variable (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
variable (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)

include hDiag hNe hKern hSlice hr in
private theorem g16A_transports_large_component
    (hSelect : ∀ T : Finset (Qubit × B), T.card = 4 →
      (∀ m ∈ T, ∃ n ∈ T, H m n ≠ 0) → (∀ m ∈ T, ∀ n, n ∉ T → H m n = 0) →
      ∃ d : GraphComp H hH, 3 ≤ (compSet H hH d).card ∧ T = compSet H hH d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) :
    ∃ c' : {d : GraphComp H hH // 3 ≤ (compSet H hH d).card},
      a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c'.1) := by
  let L := {d : GraphComp H hH // 3 ≤ (compSet H hH d).card}
  let P (d : L) : Gate := (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH d.1)
  have hMove (k : Gate) (hk : localLiftA k ∈ ctx.G)
      (hG : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice k hk).1)
      (d : L) : ∃ d' : L, k * P d * kᴴ = P d' := by
    obtain ⟨_, _, _, _, _, _, T, _, _, _, _, _, _, hT, hNoniso, hClosed, _, _, hMove, _⟩ :=
      r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d.1 d.2 k hk hG
    obtain ⟨d', hd', he⟩ := hSelect T hT hNoniso hClosed
    exact ⟨⟨d', hd'⟩, by simpa [P, mediatorSupportProj, compSet, he] using hMove⟩
  rcases r3_ge3_oneSite_dichotomy ctx hr H hH hDiag hNe hKern hSlice c hc a ha with hD | hGA
  · have hgUnit := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    choose f hf using hMove g hg hG16
    have hinj : Function.Injective f := by
      intro c₁ c₂ he
      have e : g * P c₁ * gᴴ = g * P c₂ * gᴴ := by rw [hf c₁, hf c₂, he]
      have heq : P c₁ = P c₂ := by
        have h := congrArg (fun X => gᴴ * X * g) e
        simp only [← Matrix.mul_assoc, hgUnit, Matrix.one_mul] at h
        simpa only [Matrix.mul_assoc, hgUnit, Matrix.mul_one] using h
      obtain ⟨i, hi⟩ := compSet_nonempty H hH c₁.1
      have hh := congrFun (congrFun heq (0, i)) (0, i)
      simp only [P, kronecker_support_diagonal, Matrix.diagonal_apply_eq, if_pos hi] at hh
      have hi' : i ∈ compSet H hH c₂.1 := by
        by_contra hn
        simp [hn] at hh
      exact Subtype.ext (((Finset.mem_filter.mp hi).2).symm.trans (Finset.mem_filter.mp hi').2)
    obtain ⟨d, hd⟩ := (Finite.injective_iff_surjective.mp hinj) (⟨c, hc⟩ : L)
    have hT := hf d
    rw [hd] at hT
    have haSp := (r3_classD_to_splitOrLocal ctx H hH hDiag hNe hKern hSlice c hc
      a ha (fun v => (hD v).1) (fun v => (hD v).2)).1
    obtain ⟨_, T', hT', hNoniso, hClosed, haMove⟩ :=
      r3_ge3_splitOrLocal_siteA_transports_g16_image ctx H hH hDiag hNe hKern hSlice hr
        d.1 d.2 g a hg ha hG16 _ haSp (compSet H hH c) hT
    obtain ⟨c', hc', he⟩ := hSelect T' hT' hNoniso hClosed
    exact ⟨⟨c', hc'⟩, by simpa [he] using haMove⟩
  · exact hMove a ha hGA ⟨c, hc⟩

include hDiag hNe hKern hSlice hr hLarge in
/-- If all components are large, the A-side dichotomy supplies actual component
transport for every admitted A letter once any G16 A letter is available. -/
theorem r3_ge3_g16A_component_transport_of_all_large
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (c : GraphComp H hH) :
    ∃ c' : GraphComp H hH,
      a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c') := by
  have hCard (d : GraphComp H hH) : (compSet H hH d).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d (hLarge d) g hg hG16).1
  obtain ⟨c', h⟩ := g16A_transports_large_component ctx H hH hDiag hNe hKern hSlice hr
    (fun T hc _ hClosed => by
      obtain ⟨d, he⟩ := component_of_closed_four_set H hH hCard T hc hClosed
      exact ⟨d, hLarge d, he⟩) g hg hG16 a ha c (hLarge c)
  exact ⟨c'.1, h⟩

include hDiag hNe hKern hSlice hr hLarge in
/-- On graphs with a triangle and only large components, the G16 and
split-or-local A classifications discharge every component step of the factor
route. The word may have arbitrary depth. -/
theorem r3_ge3_g16A_full_word_ppt_of_triangle_and_all_large
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  apply r3_ge3_g16A_full_word_ppt_of_triangle_and_A_component_transport ctx H hH hDiag hNe
    hKern hSlice hrB g hg hG16 hTriangle word hWord hMonoB _ ρ hρ
  intro a ha c
  exact r3_ge3_g16A_component_transport_of_all_large ctx H hH hDiag hNe hKern hSlice hr
    hLarge g hg hG16 a (hWord _ ha) c

include hDiag hNe hKern hSlice hr hLarge in
/-- With tilted B and only large components, a triangle suffices for
arbitrary-depth PPT, including the G16 branch. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_triangle_and_all_large
    (c₀ : GraphComp H hH)
    (lamB : ℝ) (hlo : -1 < lamB) (hhi : lamB < 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c₀ (hLarge c₀) hr
    hSlice lamB hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨g, hg, hG16⟩
  apply r3_ge3_g16A_full_word_ppt_of_triangle_and_all_large ctx H hH hDiag hNe hKern
    hSlice hr hLarge g hg hG16 hTriangle word hWord _ ρ hρ
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  intro h hh
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c₀ (hLarge c₀)
    hrB lamB hlo.le hhi hlo.ne' hSliceB h ((liftA_mem_swap_iff ctx h).mpr (hWord _ hh))

end LargeComponentTransport

omit [Nonempty B] in
private theorem monomial_signed_intertwining
    (H : CMatrix M M) (h : Gate) (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (D : CMatrix Qubit Qubit) (hD : D * D = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0)
    (hGraph : ∀ i j, H (π i) (π j) ≠ 0 ↔ H i j ≠ 0)
    (hRel : ∀ i j, H i j ≠ 0 → (H (π i) (π j) / H i j) • U j = D * U i)
    (T : Finset M) :
    let P := mediatorSupportProj T
    let Q := mediatorSupportProj (T.map π.toEmbedding)
    h * ((1 : CMatrix Qubit Qubit) ⊗ₖ (P * H * P)) =
      (D ⊗ₖ (Q * H * Q)) * h := by
  let P := mediatorSupportProj T
  let Q := mediatorSupportProj (T.map π.toEmbedding)
  let H₀ := P * H * P
  let H₁ := Q * H * Q
  have hH (i j : M) : H₀ i j • U i = H₁ (π i) (π j) • (D * U j) := by
    have hMem (i : M) : π i ∈ T.map π.toEmbedding ↔ i ∈ T := by
      rw [Finset.mem_map_equiv, π.symm_apply_apply]
    by_cases hi : i ∈ T <;> by_cases hj : j ∈ T
    · simp only [H₀, H₁, P, Q, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
        hMem, hi, hj, if_true, one_mul, mul_one]
      by_cases h0 : H i j = 0
      · have h1 : H (π i) (π j) = 0 := by
          by_contra hne
          exact (hGraph i j).mp hne h0
        simp [h0, h1]
      · have he := congrArg (D * ·) (hRel i j h0)
        dsimp only at he
        rw [Matrix.mul_smul, ← Matrix.mul_assoc, hD, Matrix.one_mul] at he
        have he' := congrArg (H i j • ·) he
        dsimp only at he'
        rw [smul_smul, mul_comm (H i j), div_mul_cancel₀ _ h0] at he'
        exact he'.symm
    all_goals simp [H₀, H₁, P, Q, mediatorSupportProj, Matrix.diagonal_mul, Matrix.mul_diagonal,
      hi, hj]
  change h * ((1 : CMatrix Qubit Qubit) ⊗ₖ H₀) = (D ⊗ₖ H₁) * h
  ext ⟨a, m⟩ ⟨b, j⟩
  let i := π.symm m
  have hi : π i = m := π.apply_symm_apply m
  have hLeft :
      (h * ((1 : CMatrix Qubit Qubit) ⊗ₖ H₀)) (a, m) (b, j) = U i a b * H₀ i j := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have he (y : M) : m = π y ↔ y = i := by
      rw [← hi, π.injective.eq_iff, eq_comm]
    simp [hh, Matrix.kroneckerMap_apply, Matrix.one_apply, he, mul_ite, ite_mul]
  have hRight :
      ((D ⊗ₖ H₁) * h) (a, m) (b, j) = (D * U j) a b * H₁ m (π j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (π j)]
    · simp [hh, Matrix.kroneckerMap_apply, mul_right_comm]
    · intro k _ hk
      simp [hh, hk]
    · simp
  rw [hLeft, hRight, ← hi]
  have he := congrFun (congrFun (hH i j) a) b
  simpa only [Matrix.smul_apply, smul_eq_mul, mul_comm] using he

/-- A monomial B gate intertwines the two restricted signed operators on any
coordinate support and its permuted image. The same B involution works on
every support, including unions of components. -/
theorem r3_g16_monomial_siteB_intertwines_restricted_sign
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hhG : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (π : M ≃ M) (U : M → CMatrix Qubit Qubit)
    (hU : ∀ i, (U i)ᴴ * U i = 1)
    (hh : ∀ b' m' b m, h (b', m') (b, m) = if m' = π m then U m b' b else 0) :
    ∃ D : CMatrix Qubit Qubit, D.IsHermitian ∧ D * D = 1 ∧
      ∀ T : Finset M,
        let P := mediatorSupportProj T
        let Q := mediatorSupportProj (T.map π.toEmbedding)
        h * ((1 : CMatrix Qubit Qubit) ⊗ₖ (P * H * P)) =
          (D ⊗ₖ (Q * H * Q)) * h := by
  obtain ⟨hNorm, _, D, _, hDh, hD, _, hRel⟩ :=
    r3_g16_monomial_siteB_signed_edge_transport ctx H hH hDiag hNe hKern hSlice hr
      g h hg hhG hG16 π U hU hh
  have hGraph (i j : M) : H (π i) (π j) ≠ 0 ↔ H i j ≠ 0 := by
    exact norm_ne_zero_iff.symm.trans (by rw [hNorm, norm_ne_zero_iff])
  exact ⟨D, hDh, hD, monomial_signed_intertwining H h π U D hD hh hGraph
    (fun i j hij => (hRel i j hij).2)⟩

omit [DecidableEq B] [Nonempty B] in
private theorem component_inside_closed_set (H : CMatrix M M) (hH : H.IsHermitian)
    (T : Finset M) (hClosed : ∀ m ∈ T, ∀ n, n ∉ T → H m n = 0) (i : M) (hi : i ∈ T) :
    compSet H hH (compOf H hH i) ⊆ T := by
  intro j hj
  have hp := (compOf_eq_iff H hH i j).mp (Finset.mem_filter.mp hj).2.symm
  clear hj
  induction hp with
  | refl => exact hi
  | tail _ h ih => exact by_contra fun hn => h.2 (hClosed _ ih _ hn)

omit [DecidableEq B] [Nonempty B] in
private theorem large_component_of_closed_nonisolated_four_set
    (H : CMatrix M M) (hH : H.IsHermitian) (hDiag : ∀ i, H i i = 0)
    (hEdges : ∀ c d : GraphComp H hH, (compSet H hH c).card = 2 →
      (compSet H hH d).card = 2 → c = d)
    (hLargeCard : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card →
      (compSet H hH c).card = 4)
    (T : Finset M) (hT : T.card = 4)
    (hNoniso : ∀ m ∈ T, ∃ n ∈ T, H m n ≠ 0)
    (hClosed : ∀ m ∈ T, ∀ n, n ∉ T → H m n = 0) :
    ∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card ∧ T = compSet H hH c := by
  have hCard2 (i : M) (hi : i ∈ T) : 2 ≤ (compSet H hH (compOf H hH i)).card := by
    obtain ⟨j, _, hne⟩ := hNoniso i hi
    have hij : i ≠ j := fun h => hne (h ▸ hDiag i)
    have hjC := (compOf_eq_iff H hH i j).mpr (Relation.ReflTransGen.single ⟨hij, hne⟩)
    exact Finset.one_lt_card.mpr
      ⟨i, by simp [compSet], j, by simp [compSet, hjC.symm], hij⟩
  obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < T.card)
  let c := compOf H hH i
  have hSub := component_inside_closed_set H hH T hClosed i hi
  by_cases hc : 3 ≤ (compSet H hH c).card
  · exact ⟨c, hc, (Finset.eq_of_subset_of_card_le hSub (by rw [hLargeCard c hc, hT])).symm⟩
  have hc₂ : (compSet H hH c).card = 2 := by have h := hCard2 i hi; change 2 ≤ (compSet H hH c).card at h; omega
  have hOutside : ¬ T ⊆ compSet H hH c := by
    intro h
    have h := Finset.card_le_card h
    omega
  obtain ⟨j, hj, hjc⟩ := Finset.not_subset.mp hOutside
  let d := compOf H hH j
  have hd : 3 ≤ (compSet H hH d).card := by
    by_contra hn
    have h := hCard2 j hj
    change 2 ≤ (compSet H hH d).card at h
    have hd₂ : (compSet H hH d).card = 2 := by omega
    have hjd : j ∈ compSet H hH d := by simp [d, compSet]
    exact hjc (hEdges d c hd₂ hc₂ ▸ hjd)
  have hdSub := component_inside_closed_set H hH T hClosed j hj
  exact ⟨d, hd, (Finset.eq_of_subset_of_card_le hdSub (by rw [hLargeCard d hd, hT])).symm⟩

/-- If there is at most one two-vertex component, every admitted A letter
carries large components to large components in the presence of a G16 A gate.
Isolated components remain available as spectators. -/
theorem r3_ge3_g16A_transports_large_of_at_most_one_edge_component
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hEdges : ∀ c d : GraphComp H hH, (compSet H hH c).card = 2 →
      (compSet H hH d).card = 2 → c = d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (a : Gate) (ha : localLiftA a ∈ ctx.G)
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card) :
    ∃ c' : GraphComp H hH, 3 ≤ (compSet H hH c').card ∧
      a * ((1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c)) * aᴴ =
        (1 : CMatrix Qubit Qubit) ⊗ₖ mediatorSupportProj (compSet H hH c') := by
  have hCard (d : GraphComp H hH) (hd : 3 ≤ (compSet H hH d).card) : (compSet H hH d).card = 4 :=
    (r3_g16_comp_structure ctx hr H hH hDiag hNe hKern hSlice d hd g hg hG16).1
  obtain ⟨d, h⟩ := g16A_transports_large_component ctx H hH hDiag hNe hKern hSlice hr
    (large_component_of_closed_nonisolated_four_set H hH hDiag hEdges hCard) g hg hG16 a ha c hc
  exact ⟨d.1, d.2, h⟩

/-- The G16 factor route closes all large input components if the graph has a
triangle and at most one two-vertex component. The remaining premise consists
only of rank-one inputs on the original singleton and edge components. -/
theorem r3_ge3_g16A_full_word_ppt_of_triangle_and_small_returns
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hEdges : ∀ c d : GraphComp H hH, (compSet H hH c).card = 2 →
      (compSet H hH d).card = 2 → c = d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2 →
      ∀ v : M → ℂ, (∀ i, i ∉ compSet H hH c → v i = 0) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec v (star v)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  let W := localCircuit word
  let f (c : GraphComp H hH) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ componentBlock (compOf H hH) c ρ) * Wᴴ)
  rw [partialTraceRight_eq_sum_componentPinch ctx H hKern (compOf H hH)
    (fun _ _ h => H_eq_zero_across_comp H hH h) W (localCircuit_mem_G_of_3B3 ctx word hWord) ρ]
  change (Classification.partialTranspose (∑ c, f c)).PosSemidef
  have hSum : Classification.partialTranspose (∑ c, f c) =
      ∑ c, Classification.partialTranspose (f c) := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Classification.partialTranspose, Matrix.sum_apply]
  rw [hSum]
  apply Finset.sum_induction _ Matrix.PosSemidef (fun _ _ hp hq => hp.add hq) Matrix.PosSemidef.zero
  intro c _
  let ρc := componentBlock (compOf H hH) c ρ
  have hρc := componentBlock_posSemidef (compOf H hH) c ρ hρ
  have hSupport (i j : M) (h : i ∉ compSet H hH c ∨ j ∉ compSet H hH c) :
      ρc i j = 0 := by
    dsimp only [ρc]
    rw [componentBlock_apply]
    apply if_neg
    rintro ⟨hi, hj⟩
    exact h.elim (fun e => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩))
      (fun e => e (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩))
  by_cases hc : 3 ≤ (compSet H hH c).card
  · have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
      change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
      rwa [finrank_sliceSubspaceA_r3_swap]
    have hRoute := triangle_component_factor_routes ctx H hH hDiag hNe hKern hSlice hrB
      g hg hG16 hTriangle word hWord hMonoB (3 ≤ ·)
      (fun a ha d hd => r3_ge3_g16A_transports_large_of_at_most_one_edge_component
        ctx H hH hDiag hNe hKern hSlice hr hEdges g hg hG16 a (hWord _ ha) d hd)
    exact r3_support_ppt_of_siteB_factor_route ctx word _ (hRoute c hc) ρc hρc hSupport
  · exact pure_supported_block_ppt ctx.ω.matrix W _ ρc hρc hSupport (hSmall c (by omega))

private theorem signed_probe_row_zero
    (ctx : QuantumContext B) (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (P O : CMatrix Qubit Qubit) (x y : M) (he : H x y ≠ 0) (c : Qubit)
    (hCol : ∀ a b m, b ≠ c → h (b, m) (a, x) = 0) (hO : ∀ b, O c b = 0) :
    ∀ i j, i ≠ j →
      weightedBusEffect ctx.ω.matrix
        ((localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB h)) i j = 0 := by
  let W := localLiftA g * localLiftB h
  let C := weightedBusEffect ctx.ω.matrix (Wᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * W)
  obtain ⟨d, t, ht⟩ := r3_gate_obs_in_L_complex ctx H hDiag hNe hKern W
    (ctx.hG_mul _ hg _ hh) (P ⊗ₖ O)
  change C = Matrix.diagonal d + t • H at ht
  have hxy : x ≠ y := fun eq => he (eq ▸ hDiag x)
  have hz : C x y = 0 := mixed_word_effect_zero_of_fixed_B ctx W P O x y c
    (fixed_B_column_of_mixed_word g h x c hCol) hO
  have e := congrFun (congrFun ht x) y
  rw [hz] at e
  have ht0 : t = 0 := (mul_eq_zero.mp
    (by simpa [Matrix.diagonal_apply_ne _ hxy, smul_eq_mul] using e.symm)).resolve_right he
  intro i j hij
  change C i j = 0
  rw [ht, ht0, zero_smul, add_zero, Matrix.diagonal_apply_ne _ hij]

private theorem signed_probe_zero_of_opposite_fixed_columns
    (ctx : QuantumContext B) (H : CMatrix M M) (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (x y x' y' : M) (he : H x y ≠ 0) (he' : H x' y' ≠ 0) (c : Qubit)
    (hCol : ∀ a b m, b ≠ c → h (b, m) (a, x) = 0)
    (hCol' : ∀ a b m, b ≠ 1 - c → h (b, m) (a, x') = 0) :
    ∀ (P O : CMatrix Qubit Qubit) i j, i ≠ j →
      weightedBusEffect ctx.ω.matrix
        ((localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB h)) i j = 0 := by
  intro P O i j hij
  let F : CMatrix Qubit Qubit := fun b d => if b = c then O b d else 0
  let G : CMatrix Qubit Qubit := fun b d => if b = c then 0 else O b d
  have hCG : c ≠ 1 - c := by fin_cases c <;> decide
  have hF : ∀ b, F (1 - c) b = 0 := by intro b; simp [F, hCG.symm]
  have hG : ∀ b, G c b = 0 := by simp [G]
  have h₁ := signed_probe_row_zero ctx H hDiag hNe hKern g h hg hh P F x' y' he'
    (1 - c) hCol' hF i j hij
  have h₂ := signed_probe_row_zero ctx H hDiag hNe hKern g h hg hh P G x y he c hCol hG i j hij
  have hFG : O = F + G := by ext b d; by_cases hb : b = c <;> simp [F, G, hb]
  rw [hFG, Matrix.kronecker_add, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul]
  simpa only [weightedBusEffect, Matrix.add_apply, mul_add, Finset.sum_add_distrib,
    h₁, h₂, zero_add] using congrArg₂ (· + ·) h₁ h₂

omit [DecidableEq B] [Nonempty B] in
private theorem localLiftB_pullback_on_disjoint_columns
    (h : Gate) (Y : CMatrix (Whole M) (Whole M)) (i j : M) (I J : Finset M)
    (hi : ∀ x b k, k ∉ I → h (x, k) (b, i) = 0)
    (hj : ∀ x b k, k ∉ J → h (x, k) (b, j) = 0)
    (a b a' b' : Qubit) :
    ((localLiftB h)ᴴ * Y * localLiftB h) ((a, b), i) ((a', b'), j) =
      ∑ k ∈ I, ∑ u : Qubit, ∑ l ∈ J, ∑ v : Qubit,
        star (h (u, k) (b, i)) * (Y ((a, u), k) ((a', v), l) * h (v, l) (b', j)) := by
  let L := localLiftB h
  have hRight (p : Path) (k : M) :
      (Y * localLiftB h) (p, k) ((a', b'), j) = ∑ l ∈ J, ∑ v : Qubit,
        Y (p, k) ((a', v), l) * h (v, l) (b', j) := by
    rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
    rw [← Finset.sum_subset (Finset.subset_univ J)]
    · refine Finset.sum_congr rfl fun l _ => ?_
      rw [Fintype.sum_prod_type]
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, mul_ite]
    · intro l _ hl
      apply Finset.sum_eq_zero
      rintro ⟨r, v⟩ _
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hj v b' l hl]
  change (Lᴴ * Y * L) ((a, b), i) ((a', b'), j) = _
  rw [Matrix.mul_assoc, Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm]
  rw [← Finset.sum_subset (Finset.subset_univ I)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [Fintype.sum_prod_type]
    simp only [Matrix.conjTranspose_apply, L, HeadlineShadowGQFTExclusion.localLiftB_apply,
      ite_mul, apply_ite star, star_zero, zero_mul, one_mul]
    rw [Finset.sum_eq_single a]
    · simp only [ite_true, hRight, Finset.mul_sum]
    · intro r _ hr
      simp [hr]
    · simp
  · intro k _ hk
    apply Finset.sum_eq_zero
    rintro ⟨r, u⟩ _
    simp [L, Matrix.conjTranspose_apply, HeadlineShadowGQFTExclusion.localLiftB_apply, hi u b k hk]

private theorem signed_probe_between_column_blocks
    (ctx : QuantumContext B) (g h : Gate)
    (H : CMatrix M M) (P O : CMatrix Qubit Qubit) (κ : ℂ)
    (i j : M) (I J : Finset M)
    (hi : ∀ x b k, k ∉ I → h (x, k) (b, i) = 0)
    (hj : ∀ x b k, k ∉ J → h (x, k) (b, j) = 0)
    (hAt : ∀ k ∈ I, ∀ l ∈ J, ∀ a b,
      (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (b, l) =
        (1 : CMatrix Qubit Qubit) a b * (κ * H k l)) :
    let F := localLiftA g * localLiftB h
    let σ := reducedA_r3 ctx.swap.ω.matrix
    weightedBusEffect ctx.ω.matrix (Fᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * F) i j =
      Matrix.trace ((∑ k ∈ I, ∑ l ∈ J, (κ * H k l) •
        (Matrix.of (fun a b : Qubit => h (a, l) (b, j)) * σ *
          (Matrix.of (fun a b : Qubit => h (a, k) (b, i)))ᴴ)) * O) := by
  let G := localLiftA g
  let L := localLiftB h
  let Y := Gᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * G
  let OB : CMatrix (Whole M) (Whole M) :=
    ((1 : CMatrix Qubit Qubit) ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)
  have hY : Y = OB * localLiftA (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) := by
    have hFac : (P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M) =
        OB * localLiftA (P ⊗ₖ (1 : CMatrix M M)) := by
      simp only [OB, localLiftA_kronecker, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, Matrix.mul_one]
    have hc : Gᴴ * OB = OB * Gᴴ := by
      dsimp only [G]
      rw [HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
      exact localLiftA_comm_siteB gᴴ O
    simp only [Y, hFac, ← Matrix.mul_assoc, hc, ← HeadlineShadowGQFTExclusion.localLiftA_mul,
      G, ← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
  have hY' (k : M) (hk : k ∈ I) (l : M) (hl : l ∈ J) (a b a' b' : Qubit) :
      Y ((a, b), k) ((a', b'), l) = (1 : CMatrix Qubit Qubit) a a' * O b b' * (κ * H k l) := by
    rw [hY, Matrix.mul_apply, Fintype.sum_prod_type]
    simp [OB, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type,
      HeadlineShadowGQFTExclusion.localLiftA_apply, hAt k hk l hl]
  let U (k : M) : CMatrix Qubit Qubit := fun a b => h (a, k) (b, i)
  let V (l : M) : CMatrix Qubit Qubit := fun a b => h (a, l) (b, j)
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hObs : (G * L)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) * (G * L) = Lᴴ * Y * L := by
    simp only [Y, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  change weightedBusEffect ctx.ω.matrix ((G * L)ᴴ * _ * (G * L)) i j =
     Matrix.trace ((∑ k ∈ I, ∑ l ∈ J, (κ * H k l) • (V l * σ * (U k)ᴴ)) * O)
  rw [hObs]
  simp only [weightedBusEffect, Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul]
  have htrace (k l : M) :
      Matrix.trace ((V l * σ * (U k)ᴴ) * O) =
        ∑ p : Path, ∑ q : Path, ctx.ω.matrix p q *
          ((1 : CMatrix Qubit Qubit) q.1 p.1 * ((U k)ᴴ * O * V l) q.2 p.2) := by
    rw [weightedB_trace ctx, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.trace_mul_comm (V l), Matrix.mul_assoc]
  simp_rw [htrace, Finset.mul_sum]
  have hSwap (f : M → M → Path → Path → ℂ) :
      (∑ k ∈ I, ∑ l ∈ J, ∑ p : Path, ∑ q : Path, f k l p q) =
        ∑ p : Path, ∑ q : Path, ∑ k ∈ I, ∑ l ∈ J, f k l p q := by
    calc
      _ = ∑ k ∈ I, ∑ p : Path, ∑ l ∈ J, ∑ q : Path, f k l p q :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ p : Path, ∑ k ∈ I, ∑ l ∈ J, ∑ q : Path, f k l p q := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl (fun p _ => by
        calc
          _ = ∑ k ∈ I, ∑ q : Path, ∑ l ∈ J, f k l p q :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = _ := Finset.sum_comm)
  rw [hSwap]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
  rcases p with ⟨a', b'⟩
  rcases q with ⟨a, b⟩
  rw [localLiftB_pullback_on_disjoint_columns h Y i j I J hi hj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := Qubit)) (t := J)]
  refine Finset.sum_congr rfl fun l hl => ?_
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, U, V, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    rw [hY' k hk l hl]
    ring

/-- A target row of a split-or-local gate can be recovered at one input qubit
index by a linear combination of the source labels and output qubit rows. -/
private structure SignedProbePacket (h : Gate) (m : M) where
  inputs : Finset M
  outputs : Finset M
  wire : Qubit
  weight : M → Qubit → ℂ
  width : outputs.card ≤ 2
  mem_outputs : m ∈ outputs
  leaves : ∀ i ∈ inputs, ∀ a b k, k ∉ outputs → h (a, k) (b, i) = 0
  arrives : ∀ k ∈ outputs, ∀ a b i, i ∉ inputs → h (a, k) (b, i) = 0
  hits_wire : ∀ i ∈ inputs, ∃ a, h (a, m) (wire, i) ≠ 0
  only_wire : ∀ i ∈ inputs, ∀ a k, k ≠ m → h (a, k) (wire, i) = 0
  selects : ∀ b k, ∑ i ∈ inputs, ∑ a : Qubit, weight i a * h (a, k) (b, i) =
    if b = wire ∧ k = m then 1 else 0

omit [Fintype B] [Nonempty B] in
private theorem split_probe_packet
    (h : Gate) (i j m n : M) (cu w : Qubit) (f₀ f₁ p₀ p₁ : ℂ) (hij : j ≠ i) (hmn : n ≠ m)
    (hf₀ : f₀ * star f₀ = 1) (hp₀ : p₀ * star p₀ = 1)
    (hPhase : star f₀ * f₁ + star p₀ * p₁ = 0)
    (hi₀ : ∀ a k, h (a, k) (w, i) = if a = cu ∧ k = m then f₀ else 0)
    (hi₁ : ∀ a k, h (a, k) (1 - w, i) = if a = cu ∧ k = n then f₁ else 0)
    (hj₀ : ∀ a k, h (a, k) (w, j) = if a = 1 - cu ∧ k = m then p₀ else 0)
    (hj₁ : ∀ a k, h (a, k) (1 - w, j) = if a = 1 - cu ∧ k = n then p₁ else 0)
    (hSat : ∀ k, k = m ∨ k = n → ∀ a b t, t ≠ i → t ≠ j → h (a, k) (b, t) = 0) :
    Nonempty (SignedProbePacket h m) := by
  classical
  let f (t : M) (a : Qubit) :=
    if t = i then (if a = cu then star f₀ / 2 else 0)
    else if a = 1 - cu then star p₀ / 2 else 0
  have hw (b : Qubit) : b = w ∨ b = 1 - w := by fin_cases b <;> fin_cases w <;> decide
  have hww : 1 - w ≠ w := by fin_cases w <;> decide
  have hf : f₀ ≠ 0 := fun e => by simp [e] at hf₀
  have hp : p₀ ≠ 0 := fun e => by simp [e] at hp₀
  refine ⟨⟨{i, j}, {m, n}, w, f, by simp [Finset.card_pair hmn.symm], by simp,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · intro t ht a b k hk
    have hm : k ≠ m := fun e => hk (e ▸ Finset.mem_insert_self _ _)
    have hn : k ≠ n := fun e => hk (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    rcases Finset.mem_insert.mp ht with rfl | ht
    · rcases hw b with rfl | rfl <;> simp [hi₀, hi₁, hm, hn]
    · obtain rfl := Finset.mem_singleton.mp ht
      rcases hw b with rfl | rfl <;> simp [hj₀, hj₁, hm, hn]
  · intro k hk a b t ht
    have hk' : k = m ∨ k = n := by simpa using hk
    exact hSat k hk' a b t (fun e => ht (e ▸ Finset.mem_insert_self _ _))
      (fun e => ht (e ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
  · intro t ht
    rcases Finset.mem_insert.mp ht with rfl | ht
    · exact ⟨cu, by simpa [hi₀] using hf⟩
    · obtain rfl := Finset.mem_singleton.mp ht
      exact ⟨1 - cu, by simpa [hj₀] using hp⟩
  · intro t ht a k hk
    rcases Finset.mem_insert.mp ht with rfl | ht
    · simp [hi₀, hk]
    · obtain rfl := Finset.mem_singleton.mp ht
      simp [hj₀, hk]
  · intro b k
    rw [Finset.sum_insert (by simp [hij.symm]), Finset.sum_singleton]
    have hI : ∑ a : Qubit, f i a * h (a, k) (b, i) =
        (star f₀ / 2) * h (cu, k) (b, i) := by
      simp [f, ite_mul]
    have hJ : ∑ a : Qubit, f j a * h (a, k) (b, j) =
        (star p₀ / 2) * h (1 - cu, k) (b, j) := by
      simp [f, hij, ite_mul]
    rw [hI, hJ]
    rcases hw b with rfl | rfl
    · by_cases hk : k = m
      · simp only [hi₀, hj₀, hk, and_self, ite_true]
        linear_combination (hf₀ + hp₀) / 2
      · simp [hi₀, hj₀, hk]
    · by_cases hk : k = n
      · simp only [hi₁, hj₁, hk, and_self, ite_true, hww, false_and, ite_false]
        linear_combination hPhase / 2
      · simp [hi₁, hj₁, hk, hww]

omit [Nonempty B] in
private theorem probe_packet_of_split_or_local
    (h : Gate) (S : Set M) (hSp : IsR3SplitOrLocal h S) (hR : h * hᴴ = 1) (m : M) :
    Nonempty (SignedProbePacket h m) := by
  classical
  have hRow := congrFun (congrFun hR (0, m)) (0, m)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow
  obtain ⟨⟨b, i⟩, _, hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (fun z => by rw [z] at hRow; exact zero_ne_one hRow)
  have hiHit : h (0, m) (b, i) ≠ 0 := left_ne_zero_of_mul hHit
  have hSat := r3_3B2_g_row_sat h hR S hSp
  by_cases hi : i ∈ S
  · obtain ⟨j, cu, m₀, m₁, f₀, f₁, p₀, p₁, hij, _, hm, hf₀, hf₁, hp₀, hp₁, hPhase,
      hi₀, hi₁, hj₀, hj₁⟩ := hSp.2 i hi
    have hPair : m = m₀ ∨ m = m₁ := by
      by_contra hn
      push_neg at hn
      fin_cases b
      · exact hiHit (by simp [hi₀, hn.1])
      · exact hiHit (by simp [hi₁, hn.2])
    have hSat' := hSat.2 i hi j cu m₀ m₁ f₀ f₁ p₀ p₁ hij hm hf₀ hf₁ hp₀ hp₁ hi₀ hi₁ hj₀ hj₁
    have hOrth : star f₀ * f₁ + star p₀ * p₁ = 0 := by
      calc
        _ = star f₀ * p₁ * (star p₁ * f₁) + star p₀ * p₁ := by
          linear_combination -(star f₀ * f₁) * hp₁
        _ = 0 := by rw [hPhase]; linear_combination -(star p₀ * p₁) * hf₀
    rcases hPair with rfl | rfl
    · exact split_probe_packet h i j m m₁ cu 0 f₀ f₁ p₀ p₁ hij hm.symm hf₀ hp₀ hOrth
        hi₀ (by simpa using hi₁) hj₀ (by simpa using hj₁)
        (fun k hk a b t => hSat' a b k t hk)
    · have hOrth' : star f₁ * f₀ + star p₁ * p₀ = 0 := by
        simpa only [star_add, star_mul', star_star, star_zero, mul_comm] using congrArg star hOrth
      exact split_probe_packet h i j m m₀ cu 1 f₁ f₀ p₁ p₀ hij hm hf₁ hp₁ hOrth'
        hi₁ (by simpa using hi₀) hj₁ (by simpa using hj₀)
        (fun k hk a b t => hSat' a b k t hk.symm)
  · obtain ⟨n, U, hU, hUr, hCols⟩ := hSp.1 i hi
    have hm : m = n := by by_contra hn; exact hiHit (by simp [hCols, hn])
    subst n
    let f (_ : M) (a : Qubit) := star (U a 0)
    have hW : ∃ a, U a 0 ≠ 0 := by
      by_contra hn
      push_neg at hn
      have he := congrFun (congrFun hU 0) 0
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, hn] at he
    refine ⟨⟨{i}, {m}, 0, f, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro t ht a b k hk
      obtain rfl := Finset.mem_singleton.mp ht
      simp [hCols, (show k ≠ m by simpa using hk)]
    · intro k hk a b t ht
      obtain rfl := Finset.mem_singleton.mp hk
      exact hSat.1 i hi _ U hUr hCols a b t (by simpa using ht)
    · intro t ht
      obtain rfl := Finset.mem_singleton.mp ht
      obtain ⟨a, h⟩ := hW
      exact ⟨a, by simpa [hCols] using h⟩
    · intro t ht a k hk
      obtain rfl := Finset.mem_singleton.mp ht
      simp [hCols, hk]
    · intro b k
      rw [Finset.sum_singleton]
      by_cases hk : k = m
      · have he := congrFun (congrFun hU 0) b
        simpa [f, hCols, hk, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm] using he
      · simp [hCols, hk]

omit [Nonempty B] in
private theorem probe_packets_disjoint
    (h : Gate) (hR : h * hᴴ = 1) (m n : M) (A : SignedProbePacket h m) (C : SignedProbePacket h n)
    (hSep : (m ≠ n ∧ A.wire = C.wire) ∨ n ∉ A.outputs) :
    Disjoint A.inputs C.inputs ∧ Disjoint A.outputs C.outputs := by
  have hI : Disjoint A.inputs C.inputs := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    obtain ⟨b, hb⟩ := C.hits_wire i hj
    rcases hSep with ⟨hmn, hEq⟩ | hOut
    · rw [← hEq] at hb
      exact hb (A.only_wire i hi b n hmn.symm)
    · exact hb (A.leaves i hi b C.wire n hOut)
  refine ⟨hI, Finset.disjoint_left.mpr fun k hk hl => ?_⟩
  have hRow := congrFun (congrFun hR (0, k)) (0, k)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hRow
  obtain ⟨⟨b, i⟩, _, hHit⟩ := Finset.exists_ne_zero_of_sum_ne_zero
    (fun z => by rw [z] at hRow; exact zero_ne_one hRow)
  have he : h (0, k) (b, i) ≠ 0 := left_ne_zero_of_mul hHit
  exact Finset.disjoint_left.mp hI (by by_contra hn; exact he (A.arrives k hk 0 b i hn))
    (by by_contra hn; exact he (C.arrives k hl 0 b i hn))

private theorem probe_packet_contraction
    (ctx : QuantumContext B) (g h : Gate)
    (H : CMatrix M M) (P : CMatrix Qubit Qubit) (κ : ℂ)
    (m n : M) (A : SignedProbePacket h m) (C : SignedProbePacket h n)
    (hInputs : Disjoint A.inputs C.inputs)
    (hAt : ∀ k ∈ A.outputs, ∀ l ∈ C.outputs, ∀ a b,
      (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (b, l) =
        (1 : CMatrix Qubit Qubit) a b * (κ * H k l))
    (hZero : ∀ (O : CMatrix Qubit Qubit) i j, i ≠ j →
      weightedBusEffect ctx.ω.matrix
        ((localLiftA g * localLiftB h)ᴴ * ((P ⊗ₖ O) ⊗ₖ (1 : CMatrix M M)) *
          (localLiftA g * localLiftB h)) i j = 0) :
    (κ * H m n) * reducedA_r3 ctx.swap.ω.matrix C.wire A.wire = 0 := by
  let σ := reducedA_r3 ctx.swap.ω.matrix
  let R (s : M) (E : SignedProbePacket h s) : CMatrix (E.inputs × Qubit) (Qubit × E.outputs) :=
    fun i k => h (i.2, k.2.1) (k.1, i.1.1)
  let D : CMatrix (Qubit × C.outputs) (Qubit × A.outputs) :=
    fun l k => (κ * H k.2.1 l.2.1) * σ l.1 k.1
  let L (s : M) (E : SignedProbePacket h s) : CMatrix Unit (E.inputs × Qubit) :=
    fun _ i => E.weight i.1.1 i.2
  let pos (s : M) (E : SignedProbePacket h s) : Qubit × E.outputs :=
    (E.wire, ⟨s, E.mem_outputs⟩)
  have hSelect (s : M) (E : SignedProbePacket h s) :
      L s E * R s E = Matrix.single () (pos s E) 1 := by
    ext ⟨⟩ ⟨b, k⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [L, R]
    rw [Finset.sum_coe_sort E.inputs (fun i => ∑ a : Qubit, E.weight i a * h (a, k.1) (b, i))]
    simpa [pos, Matrix.single_apply, Subtype.ext_iff, eq_comm] using E.selects b k.1
  have hRZero : R n C * D * (R m A)ᴴ = 0 := by
    ext ⟨j, v⟩ ⟨i, u⟩
    let U (k : M) : CMatrix Qubit Qubit := fun a b => h (a, k) (b, i.1)
    let V (l : M) : CMatrix Qubit Qubit := fun a b => h (a, l) (b, j.1)
    have hij : i.1 ≠ j.1 := fun e => Finset.disjoint_left.mp hInputs i.2 (e ▸ j.2)
    have hMat : (∑ k ∈ A.outputs, ∑ l ∈ C.outputs, (κ * H k l) •
        (V l * σ * (U k)ᴴ)) = 0 := by
      apply eq_zero_of_trace_mul_eq_zero
      intro O
      exact (signed_probe_between_column_blocks ctx g h H P O κ i.1 j.1 A.outputs C.outputs
        (A.leaves i.1 i.2) (C.leaves j.1 j.2) hAt).symm.trans (hZero O _ _ hij)
    have hEntry := congrFun (congrFun hMat v) u
    change (R n C * D * (R m A)ᴴ) (j, v) (i, u) = 0
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul] at hEntry
    rw [← hEntry]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, R, D, U, V,
      Finset.sum_mul, Finset.mul_sum, Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := Finset.univ (α := Qubit)) (t := Finset.univ (α := A.outputs))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := Qubit)) (t := Finset.univ (α := C.outputs))]
    rw [Finset.sum_coe_sort A.outputs (fun k =>
      ∑ l : C.outputs, ∑ a : Qubit, ∑ b : Qubit,
        h (v, l.1) (b, j.1) * (κ * H k l.1 * σ b a) * star (h (u, k) (a, i.1)))]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_coe_sort C.outputs (fun l => ∑ a : Qubit, ∑ b : Qubit,
      h (v, l) (b, j.1) * (κ * H k l * σ b a) * star (h (u, k) (a, i.1)))]
    refine Finset.sum_congr rfl fun l _ => ?_
    exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have hR := congrArg (fun X => L n C * X * (L m A)ᴴ) hRZero
  have hContract : (L n C * R n C) * D * (L m A * R m A)ᴴ = 0 := by
    simpa only [Matrix.mul_assoc, Matrix.mul_zero, Matrix.zero_mul, Matrix.conjTranspose_mul] using hR
  rw [hSelect, hSelect] at hContract
  have h := congrFun (congrFun hContract ()) ()
  simpa [Matrix.conjTranspose_single, Matrix.single_mul_mul_single, D, pos, σ] using h

/-- When every label is nonisolated, a split pair supplies opposite fixed
qubit rows on signed edges. A triangle detects the resulting vanishing
through a common input qubit index. A marginal with all four nonzero entries
detects it on any component of size at least three. -/
theorem r3_ge3_g16_siteB_no_split_of_nonisolated_and_probe_detection
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix))
    (g h : Gate) (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (S : Set M) (hSp : IsR3SplitOrLocal h S)
    (hNoniso : ∀ i : M, ∃ j : M, H i j ≠ 0)
    (hDetect : (∃ i j k : M, H i j ≠ 0 ∧ H i k ≠ 0 ∧ H j k ≠ 0) ∨
      ((∀ a b : Qubit, reducedA_r3 ctx.swap.ω.matrix a b ≠ 0) ∧
        ∃ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)) :
    S = ∅ := by
  by_contra hNonempty
  obtain ⟨i, hi⟩ := Set.nonempty_iff_ne_empty.mpr hNonempty
  obtain ⟨j, c, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hi₀, hi₁, hj₀, hj₁⟩ := hSp.2 i hi
  have hiCol (a b : Qubit) (k : M) (hb : b ≠ c) : h (b, k) (a, i) = 0 := by
    fin_cases a
    · simp [hi₀, hb]
    · simp [hi₁, hb]
  have hjCol (a b : Qubit) (k : M) (hb : b ≠ 1 - c) : h (b, k) (a, j) = 0 := by
    fin_cases a
    · simp [hj₀, hb]
    · simp [hj₁, hb]
  obtain ⟨i', hi'⟩ := hNoniso i
  obtain ⟨j', hj'⟩ := hNoniso j
  have hZero := signed_probe_zero_of_opposite_fixed_columns ctx H hDiag hNe hKern g h hg hh
    i i' j j' hi' hj' c hiCol hjCol
  obtain ⟨P, κ, hκ, hAt⟩ := g16_pauli_offdiag_blocks ctx H hH hDiag hNe hKern hSlice g hg hG16
  let σ := reducedA_r3 ctx.swap.ω.matrix
  have hhR := localLiftA_unitary_right h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).2
  have hPacket (m : M) := (probe_packet_of_split_or_local h S hSp hhR m).some
  have hKill (m n : M) (A : SignedProbePacket h m) (C : SignedProbePacket h n)
      (hSep : (m ≠ n ∧ A.wire = C.wire) ∨ n ∉ A.outputs)
      (hHmn : H m n ≠ 0) (hσ : σ C.wire A.wire ≠ 0) : False := by
    obtain ⟨hDisjI, hDisjO⟩ := probe_packets_disjoint h hhR m n A C hSep
    have hAt' (k : M) (hk : k ∈ A.outputs) (l : M) (hl : l ∈ C.outputs) :
        ∀ a b, (gᴴ * (P ⊗ₖ (1 : CMatrix M M)) * g) (a, k) (b, l) =
          (1 : CMatrix Qubit Qubit) a b * (κ * H k l) :=
      hAt k l (hNoniso k) (fun e => Finset.disjoint_left.mp hDisjO hk (e ▸ hl))
    exact mul_ne_zero (mul_ne_zero hκ hHmn) hσ
      (probe_packet_contraction ctx g h H P κ m n A C hDisjI hAt' (hZero P))
  rcases hDetect with ⟨x, y, z, hxy, hxz, hyz⟩ | ⟨hAll, d, hd⟩
  · have hDiagPos (a : Qubit) : σ a a ≠ 0 := by
      let v : Qubit → ℂ := fun i => if i = a then 1 else 0
      have hv : v ≠ 0 := by
        intro he
        have he' := congrFun he a
        simp [v] at he'
      have hp := reducedA_r3_posDef_of_finrank_ge2 ctx.swap.ω hrB v hv
      intro hZ
      change 0 < (star v ⬝ᵥ σ.mulVec v).re at hp
      simp [v, dotProduct, Matrix.mulVec, mul_ite, ite_mul, hZ] at hp
    have hSame (a b : M) (he : H a b ≠ 0)
        (hw : (hPacket a).wire = (hPacket b).wire) : False := by
      have hne : a ≠ b := fun e => he (e ▸ hDiag a)
      exact hKill a b (hPacket a) (hPacket b) (Or.inl ⟨hne, hw⟩) he
        (by rw [← hw]; exact hDiagPos _)
    have hColors (a b c : Qubit) : a = b ∨ a = c ∨ b = c := by
      fin_cases a <;> fin_cases b <;> fin_cases c <;> decide
    rcases hColors (hPacket x).wire (hPacket y).wire (hPacket z).wire with h | h | h
    · exact hSame x y hxy h
    · exact hSame x z hxz h
    · exact hSame y z hyz h
  · obtain ⟨x, _, y, z, hxy, hxz, hyz, hHy, hHz⟩ :=
      exists_two_neighbors_in_large_component H hH d hd
    let A := hPacket x
    by_cases hy : y ∈ A.outputs
    · have hz : z ∉ A.outputs := by
        intro h
        have hSub : ({x, y, z} : Finset M) ⊆ A.outputs := by
          simp [Finset.insert_subset, A.mem_outputs, hy, h]
        have hCard := Finset.card_le_card hSub
        have h₃ : ({x, y, z} : Finset M).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz]
        rw [h₃] at hCard
        have hWidth := A.width
        omega
      exact hKill x z A (hPacket z) (Or.inr hz) hHz (hAll _ _)
    · exact hKill x y A (hPacket y) (Or.inr hy) hHy (hAll _ _)

/-- For equatorial B on a graph with a triangle and only large components,
the signed probe supplies B monomiality, so the full-word G16 return needs no
additional uniformity or transport premise. -/
theorem r3_ge3_g16A_equatorialB_ppt_of_triangle_and_all_large
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hLarge : ∀ c : GraphComp H hH, 3 ≤ (compSet H hH c).card)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hNoniso (x : M) : ∃ y : M, H x y ≠ 0 := by
    let c := compOf H hH x
    have hx : x ∈ compSet H hH c := by simp [c, compSet]
    have hNot : ¬ compSet H hH c ⊆ {x} := by
      intro hz
      have he := Finset.card_le_card hz
      rw [Finset.card_singleton] at he
      have h := hLarge c
      omega
    obtain ⟨y, hy, hyx⟩ := Finset.not_subset.mp hNot
    have hPath := (compOf_eq_iff H hH x y).mp ((Finset.mem_filter.mp hy).2).symm
    cases hPath using Relation.ReflTransGen.head_induction_on with
    | refl => exact (hyx (Finset.mem_singleton_self _)).elim
    | @head u v hv _ _ => exact ⟨v, hv.2⟩
  apply r3_ge3_g16A_full_word_ppt_of_triangle_and_all_large ctx H hH hDiag hNe hKern hSlice hr
    hLarge g hg hG16 hTriangle word hWord _ ρ hρ
  intro h hh
  have hhG : localLiftB h ∈ ctx.G := hWord _ hh
  let c : GraphComp H hH := compOf H hH (0, Classical.choice ‹Nonempty B›)
  obtain ⟨S, hSp⟩ := r3_ge3_g16A_siteB_split_or_local ctx H hH hDiag hNe hKern
    hSlice hSliceB c (hLarge c) hr ⟨g, hg, hG16⟩ h hhG
  have hS := r3_ge3_g16_siteB_no_split_of_nonisolated_and_probe_detection
    ctx H hH hDiag hNe hKern hSlice hrB g h hg hhG hG16 S hSp hNoniso (Or.inl hTriangle)
  rwa [hS] at hSp

/-- A word with monomial B letters cannot carry a spectator label into
the large sector if there is at most one two-vertex component. -/
theorem r3_ge3_g16A_word_small_to_large_zero
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSlice : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (hEdges : ∀ c d : GraphComp H hH, (compSet H hH c).card = 2 →
      (compSet H hH d).card = 2 → c = d)
    (g : Gate) (hg : localLiftA g ∈ ctx.G)
    (hG16 : IsR3G16Gate (r3BlockFamily_of_ctx_localA ctx H hH hDiag hNe hKern (-1) hSlice g hg).1)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMonoB : ∀ h, LocalLetter.siteB h ∈ word → IsR3SplitOrLocal h ∅)
    (i j : M) (hi : (compSet H hH (compOf H hH i)).card ≤ 2)
    (hj : 3 ≤ (compSet H hH (compOf H hH j)).card) (p q : Path) :
    localCircuit word (q, j) (p, i) = 0 := by
  let large (k : M) := 3 ≤ (compSet H hH (compOf H hH k)).card
  have hLetter (l : LocalLetter B) (hl : l ∈ word)
      (i j : M) (hi : ¬ large i) (hj : large j) (p q : Path) :
      l.toMatrix (q, j) (p, i) = 0 := by
    cases l with
    | siteA a =>
      have ha : localLiftA a ∈ ctx.G := hWord _ hl
      have ha' : localLiftA aᴴ ∈ ctx.G := by
        rw [← HeadlineShadowGQFTExclusion.localLiftA_conjTranspose]
        exact ctx.hG_adj _ ha
      obtain ⟨d, hd, hm⟩ := r3_ge3_g16A_transports_large_of_at_most_one_edge_component
        ctx H hH hDiag hNe hKern hSlice hr hEdges g hg hG16 aᴴ ha' _ hj
      have hua := localLiftA_unitary_right a (ctx.hG_unit _ ha).2
      have hj' : j ∈ compSet H hH (compOf H hH j) := by simp [compSet]
      have hi' : i ∉ compSet H hH d := by
        intro h
        have he := (Finset.mem_filter.mp h).2
        exact hi (by simpa [large, he] using hd)
      have h := congrArg (· * aᴴ) hm
      dsimp only at h
      rw [Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc (aᴴ * _), hua, Matrix.mul_one] at h
      have he := congrFun (congrFun h (p.1, i)) (q.1, j)
      rw [kronecker_support_diagonal, kronecker_support_diagonal, Matrix.mul_diagonal,
        Matrix.diagonal_mul, if_pos hj', if_neg hi', mul_one, zero_mul, Matrix.conjTranspose_apply] at he
      change localLiftA a (q, j) (p, i) = 0
      rcases p with ⟨p₁,p₂⟩
      rcases q with ⟨q₁,q₂⟩
      simp [HeadlineShadowGQFTExclusion.localLiftA_apply, star_eq_zero.mp he]
    | siteB h =>
      have hh : localLiftB h ∈ ctx.G := hWord _ hl
      have hhU := localLiftA_unitary_left h (ctx.swap.hG_unit _ ((liftA_mem_swap_iff ctx h).mpr hh)).1
      obtain ⟨π, U, hU, hCols⟩ := monomial_columns_of_empty_split h hhU (hMonoB h hl)
      obtain ⟨hGraph, _⟩ := r3_g16_monomial_siteB_edge_law ctx H hH hDiag hNe hKern
        hSlice g h hg hh hG16 π U hU hCols
      have hn : j ≠ π i := by
        intro e
        subst j
        have he := congrArg Finset.card (compSet_map_edge_permutation H hH π hGraph i)
        rw [Finset.card_map] at he
        exact hi (by simpa only [large, he] using hj)
      change localLiftB h (q, j) (p, i) = 0
      rcases p with ⟨p₁,p₂⟩
      rcases q with ⟨q₁,q₂⟩
      simp [HeadlineShadowGQFTExclusion.localLiftB_apply, hCols, hn]
  have hWordZero (w : List (LocalLetter B)) (hw : ∀ l ∈ w, l ∈ word) :
      ∀ i j : M, ¬ large i → large j → ∀ p q : Path,
        localCircuit w (q, j) (p, i) = 0 := by
    induction w with
    | nil =>
      intro i j hi hj p q
      change (1 : CMatrix (Whole M) (Whole M)) (q, j) (p, i) = 0
      apply Matrix.one_apply_ne
      intro e
      have e' : j = i := congrArg Prod.snd e
      exact hi (e' ▸ hj)
    | cons l w ih =>
      intro i j hi hj p q
      change (localCircuit w * l.toMatrix) (q, j) (p, i) = 0
      rw [Matrix.mul_apply]
      apply Finset.sum_eq_zero
      rintro ⟨r, k⟩ _
      by_cases hk : large k
      · rw [hLetter l (hw l (List.mem_cons_self ..)) i k hi hk p r, mul_zero]
      · rw [ih (fun l hl => hw l (List.mem_cons_of_mem _ hl)) k j hk hj r q, zero_mul]
  exact hWordZero word (fun _ h => h) i j (by dsimp [large]; omega) hj p q

/-- The tilted classification supplies the monomial B premise. For a graph
with a triangle and at most one edge component, the only remaining readouts
are rank-one inputs on the original small components. -/
theorem r3_ge3_equatorialA_tiltedB_ppt_of_triangle_and_small_returns
    (ctx : QuantumContext B) (H : CMatrix M M) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hr : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix))
    (c : GraphComp H hH) (hc : 3 ≤ (compSet H hH c).card)
    (lamB : ℝ) (hlo : -1 < lamB) (hhi : lamB < 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + (lamB : ℂ) * Y 1 1 = 0)
    (hEdges : ∀ c d : GraphComp H hH, (compSet H hH c).card = 2 →
      (compSet H hH d).card = 2 → c = d)
    (hTriangle : ∃ x y z, H x y ≠ 0 ∧ H x z ≠ 0 ∧ H y z ≠ 0)
    (word : List (LocalLetter B)) (hWord : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hSmall : ∀ c : GraphComp H hH, (compSet H hH c).card ≤ 2 →
      ∀ v : M → ℂ, (∀ i, i ∉ compSet H hH c → v i = 0) →
      (Classification.partialTranspose (partialTraceRight
        (localCircuit word * (ctx.ω.matrix ⊗ₖ Matrix.vecMulVec v (star v)) *
          (localCircuit word)ᴴ))).PosSemidef)
    (ρ : CMatrix M M) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit word)ᴴ))).PosSemidef := by
  apply r3_ge3_equatorialA_tiltedB_ppt_of_g16 ctx H hH hDiag hNe hKern c hc hr
    hSliceA lamB hlo hhi hSliceB word hWord ρ hρ
  rintro ⟨g, hg, hG16⟩
  apply r3_ge3_g16A_full_word_ppt_of_triangle_and_small_returns ctx H hH hDiag hNe hKern
    hSliceA hr hEdges g hg hG16 hTriangle word hWord _ hSmall ρ hρ
  have hrB : 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 ctx.swap.ω.matrix) := by
    change 2 ≤ Module.finrank ℂ (sliceSubspaceA_r3 (swapPathMatrix ctx.ω.matrix))
    rwa [finrank_sliceSubspaceA_r3_swap]
  have hKernB := fun X => (swap_kernel ctx X).trans (hKern X)
  intro h hh
  exact r3_ge3_tilted_split_or_local_empty ctx.swap H hH hDiag hNe hKernB c hc hrB lamB
    hlo.le hhi hlo.ne' hSliceB h ((liftA_mem_swap_iff ctx h).mpr (hWord _ hh))

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3G16Close
