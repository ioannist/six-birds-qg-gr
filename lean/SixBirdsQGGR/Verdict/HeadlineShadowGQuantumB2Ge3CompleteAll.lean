import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll

open FrozenCarrier Semantics ConcreteSemantics Mediation Process
open HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R12ClockedGraphs
open HeadlineShadowGQuantumB2FourVertexCore (IsPassiveColSlice)
open HeadlineShadowGQuantumB2FourVertexClose (IsMediatorDiag IsProductLocalA)
open HeadlineShadowGQuantumB2Ge3FinalMaster
open private passive_edge_probe_factorization ctx_matter_matUnit_edge_ratio
  output_matUnit_entry unit_scaled_vec_projectors constant_column_of_distance_two
  output_matUnit_fibre_composition mediatorDiag_fibre_unitary
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem diagonal_mul_unit_eq_zero_iff {M : Type*} [Fintype M] [DecidableEq M]
    (d : M → ℂ) (A : CMatrix M M) (hA : IsUnit A) (i : M) :
    (∀ j, (Matrix.diagonal d * A) i j = 0) ↔ d i = 0 := by
  constructor
  · intro h
    have he : Matrix.diagonal d * A = Matrix.diagonal (Function.update d i 0) * A := by
      ext k j
      by_cases hk : k = i
      · subst k
        rw [h, Matrix.diagonal_mul, Function.update_self, zero_mul]
      · simp only [Matrix.diagonal_mul, Function.update_of_ne hk]
    have hz := congrFun (congrFun (hA.mul_right_cancel he) i) i
    simpa only [Matrix.diagonal_apply_eq, Function.update_self] using hz
  · intro h j
    rw [Matrix.diagonal_mul, h, zero_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem singular_probe_column
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (E : (Qubit × B) → (Qubit × B) → CMatrix Qubit Qubit)
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (K : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hU : ∀ i, IsUnit (U i))
    (hSymm : ∀ q i j, K q j i = 0 ↔ K q i j = 0)
    (hFactor : ∀ i j, E i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ)
    (hRef : ∀ i j, H i j ≠ 0 → E i j = (H i j / H a b) • E a b)
    (hProbe : E a b ≠ 0 ∧ ¬ IsUnit (E a b)) :
    ∃ q, K q a b ≠ 0 ∧ ∀ t, t ≠ q → ∀ i j, H i j ≠ 0 → K t i j = 0 := by
  let D (i j : Qubit × B) : CMatrix Qubit Qubit := Matrix.diagonal (fun q => K q i j)
  change ∀ i j, E i j = U j * D i j * (U i)ᴴ at hFactor
  have hUadj (i : Qubit × B) : IsUnit (U i)ᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp (hU i)))
  have hSingular (i j : Qubit × B) (hij : H i j ≠ 0) : ¬ IsUnit (D i j) := by
    intro hd
    have he : IsUnit (E i j) := by
      rw [hFactor]
      exact ((hU j).mul hd).mul (hUadj i)
    rw [hRef i j hij, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
      isUnit_iff_ne_zero] at he
    apply hProbe.2
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    exact he (by rw [hz, mul_zero])
  have hSameTarget (q : Qubit) (i k j : Qubit × B) (hij : H i j ≠ 0)
      (hkj : H k j ≠ 0) : K q i j = 0 ↔ K q k j = 0 := by
    have he : H k j • E i j = H i j • E k j := by
      rw [hRef i j hij, hRef k j hkj, smul_smul, smul_smul]
      congr 1
      ring
    rw [hFactor, hFactor] at he
    simp only [Matrix.mul_assoc, ← Matrix.mul_smul] at he
    have he' := (hU j).mul_left_cancel he
    have hzero1 : (∀ s, (H k j • (D i j * (U i)ᴴ)) q s = 0) ↔ K q i j = 0 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hkj, false_or] using
        diagonal_mul_unit_eq_zero_iff (fun t => K t i j) (U i)ᴴ (hUadj i) q
    have hzero2 : (∀ s, (H i j • (D k j * (U k)ᴴ)) q s = 0) ↔ K q k j = 0 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hij, false_or] using
        diagonal_mul_unit_eq_zero_iff (fun t => K t k j) (U k)ᴴ (hUadj k) q
    rw [← hzero1, ← hzero2]
    apply Iff.of_eq
    simpa only [Matrix.mul_smul] using
      congrArg (fun A : CMatrix Qubit Qubit => ∀ s, A q s = 0) he'
  have hNeq (i j : Qubit × B) (hij : H i j ≠ 0) : i ≠ j :=
    fun e => hij (e ▸ hDiag j)
  have hFlip (i j : Qubit × B) (hij : H i j ≠ 0) : H j i ≠ 0 :=
    (graphAdj_symm H hH ⟨hNeq i j hij, hij⟩).2
  obtain ⟨q, hq⟩ : ∃ q, K q a b ≠ 0 := by
    by_contra! he
    apply hProbe.1
    rw [hFactor]
    simp [D, he]
  have hReach (j : Qubit × B) : ∀ i, H i j ≠ 0 → K q i j ≠ 0 := by
    induction hConn b j with
    | refl => exact fun i hi => (hSameTarget q a i b hab hi).not.mp hq
    | @tail j k _ hEdge ih =>
      have hj := ih k (hFlip j k hEdge.2)
      exact fun i hi => (hSameTarget q j i k hEdge.2 hi).not.mp
        ((hSymm q j k).not.mp hj)
  have hIsolate (t : Qubit) (ht : t ≠ q) (i j : Qubit × B) (hij : H i j ≠ 0) :
      K t i j = 0 := by
    by_contra hn
    apply hSingular i j hij
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro k
    apply isUnit_iff_ne_zero.mpr
    fin_cases q <;> fin_cases t <;> fin_cases k <;> first
      | exact (ht rfl).elim
      | exact hReach j i hij
      | exact hn
  exact ⟨q, hq, hIsolate⟩

/-- A nonzero singular local probe tested by a Hermitian site-B observable
isolates a column when the two passive site-A rays span the qubit at each
mediator label. The isolation is derived on every edge of any connected
strict shadow, including bipartite shadows. -/
theorem ctx_passive_singular_probe_scalar_on_one_column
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
    (hIndependent : ∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r)))
    (Q : CMatrix Qubit Qubit) (hQ : Q.IsHermitian)
    (hProbe :
      let W := localLiftB h * localLiftA g
      let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
      let P := ∑ r : Qubit, ∑ s : Qubit, Q s r • R.submatrix (fun t => (t,r)) (fun t => (t,s))
      P ≠ 0 ∧ ¬ IsUnit P) :
    ∃ q : Qubit, ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let W := localLiftB h * localLiftA g
  let R (i j : Qubit × B) := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)
  let E (i j : Qubit × B) : CMatrix Qubit Qubit :=
    ∑ r : Qubit, ∑ s : Qubit, Q s r • (R i j).submatrix (fun t => (t,r)) (fun t => (t,s))
  let U (i : Qubit × B) : CMatrix Qubit Qubit := Matrix.of (fun r t => u t i r)
  let F (t r s : Qubit) := (V t)ᴴ *
    (∑ p : Qubit, (w (t,p) : ℂ) • ((gBlk h s p)ᴴ * gBlk h r p)) * V t
  let K (t : Qubit) := ∑ r : Qubit, ∑ s : Qubit, Q s r • F t r s
  change E a b ≠ 0 ∧ ¬ IsUnit (E a b) at hProbe
  have hFactor (i j : Qubit × B) :
      E i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ := by
    have hb (r s : Qubit) :
        (R i j).submatrix (fun t => (t,r)) (fun t => (t,s)) =
          U j * Matrix.diagonal (fun q => F q r s i j) * (U i)ᴴ := by
      simp only [R, hω]
      exact passive_edge_probe_factorization w g h V u hBlk r s i j
    have hd :
        Matrix.diagonal (fun q => K q i j) =
          ∑ r : Qubit, ∑ s : Qubit, Q s r • Matrix.diagonal (fun q => F q r s i j) := by
      ext i₀ j₀
      by_cases he : i₀ = j₀
      · subst j₀
        simp [K, Matrix.sum_apply, Matrix.smul_apply]
      · simp [he, Matrix.sum_apply, Matrix.smul_apply]
    rw [hd]
    simp only [E, hb, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hKH (q : Qubit) : (K q)ᴴ = K q := by
    have hF (r s : Qubit) : (F q r s)ᴴ = F q s r := by
      simp [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.mul_assoc]
    have hQ' (r s : Qubit) : star (Q s r) = Q r s :=
      congrFun (congrFun hQ.eq r) s
    simp only [K, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, hF, hQ']
    exact Finset.sum_comm
  have hSymm (q : Qubit) (i j : Qubit × B) : K q j i = 0 ↔ K q i j = 0 := by
    have he := congrFun (congrFun (hKH q) i) j
    simp only [Matrix.conjTranspose_apply, ← he, star_eq_zero]
  have hW := ctx.hG_mul _ hh _ hg
  have hRatio (i j k l : Qubit × B) (hij : H i j ≠ 0) (hkl : H k l ≠ 0) :
      H k l • E i j = H i j • E k l := by
    simp only [E, Finset.smul_sum, smul_comm (H k l), smul_comm (H i j)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext x y
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j k l
      (fun e => hij (e ▸ hDiag j)) (fun e => hkl (e ▸ hDiag l)) (x,r) (y,s)
  have hRef (i j : Qubit × B) (hij : H i j ≠ 0) : E i j = (H i j / H a b) • E a b := by
    apply smul_right_injective (CMatrix Qubit Qubit) hab
    change H a b • E i j = H a b • ((H i j / H a b) • E a b)
    rw [hRatio i j a b hij hab, smul_smul, mul_div_cancel₀ _ hab]
  obtain ⟨q, hq, hIsolate⟩ := singular_probe_column H hH hDiag hConn a b hab E U K
    hIndependent hSymm hFactor hRef hProbe
  have hRank (i j : Qubit × B) (hij : H i j ≠ 0) (r s : Qubit) :
      E i j r s = u q j r * K q i j * star (u q i s) := by
    rw [hFactor, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single q]
    · intro t _ ht
      rw [hIsolate t ht i j hij, mul_zero, zero_mul]
    · simp
  have hVec (i : Qubit × B) : ∃ r, u q i r ≠ 0 := by
    by_contra! he
    simpa [he] using hNorm q i
  obtain ⟨r₀, hr₀⟩ := hVec b
  obtain ⟨s₀, hs₀⟩ := hVec a
  have hKne (i j : Qubit × B) (hij : H i j ≠ 0) : K q i j ≠ 0 := by
    intro hk
    have he := congrFun (congrFun (hRatio i j a b hij hab) r₀) s₀
    simp only [Matrix.smul_apply, smul_eq_mul, hRank _ _ hij, hRank _ _ hab,
      hk, mul_zero, zero_mul] at he
    exact (mul_ne_zero hij (mul_ne_zero (mul_ne_zero hr₀ hq) (star_ne_zero.mpr hs₀))) he.symm
  refine ⟨q, fun r s => ?_⟩
  let P (i : Qubit × B) : ℂ := star (u q i r) * u q i s
  have hConst (i : Qubit × B) : P a = P i := by
    induction hConn a i with
    | refl => rfl
    | @tail j k _ hEdge ih =>
      refine ih.trans ?_
      have hjk := hEdge.2
      have hkj := (graphAdj_symm H hH hEdge).2
      obtain ⟨t, ht⟩ := hVec k
      apply unit_scaled_vec_projectors (u q j) (u q k)
        (H j k * K q k j * star (u q k t))
        (H k j * K q j k * star (u q j t))
        (mul_ne_zero (mul_ne_zero hjk (hKne k j hkj)) (star_ne_zero.mpr ht))
        (hNorm q j) (hNorm q k) _ r s
      intro x
      have he := congrFun (congrFun (hRatio k j j k hkj hjk) x) t
      simp only [Matrix.smul_apply, smul_eq_mul, hRank _ _ hkj, hRank _ _ hjk] at he
      linear_combination he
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


open HeadlineShadowGQuantumB2ShiftedAndR2Close (gBlk_conjTranspose)

private theorem passive_grams_of_one_scalar_column {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : g * gᴴ = 1)
    (V : Qubit → CMatrix M M) (u : Qubit → M → Qubit → ℂ)
    (hV : ∀ q, (V q)ᴴ * V q = 1)
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (q : Qubit) (hq : ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1) :
    ∀ t r s, ∃ z : ℂ, (gBlk g r t)ᴴ * gBlk g s t = z • 1 := by
  have hVr (t : Qubit) : V t * (V t)ᴴ = 1 := mul_eq_one_comm.mp (hV t)
  have hEq (r s t : Qubit) : gBlk g r t * (gBlk g s t)ᴴ =
      V t * ((gBlk g s t)ᴴ * gBlk g r t) * (V t)ᴴ := by
    let D (a : Qubit) : CMatrix M M := Matrix.diagonal (fun i => u t i a)
    have hD : D r * (D s)ᴴ = (D s)ᴴ * D r := by
      simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
      congr 1
      funext i
      exact mul_comm (u t i r) (star (u t i s))
    have hCancel (X : CMatrix M M) : (V t)ᴴ * (V t * X) = X := by
      rw [← Matrix.mul_assoc, hV, one_mul]
    simp only [hBlk]
    change (V t * D r) * (V t * D s)ᴴ = V t * ((V t * D s)ᴴ * (V t * D r)) * (V t)ᴴ
    rw [Matrix.conjTranspose_mul]
    simp only [Matrix.mul_assoc, hCancel]
    simp only [← Matrix.mul_assoc (D r) (D s)ᴴ, hD, Matrix.mul_assoc]
  intro t s r
  by_cases he : t = q
  · exact he.symm ▸ hq s r
  obtain ⟨z,hz⟩ := hq s r
  have hq' : gBlk g r q * (gBlk g s q)ᴴ = z • 1 := by
    rw [hEq, hz, Matrix.mul_smul, Matrix.smul_mul, mul_one, hVr]
  have hSum := gBlk_col_gram_sum gᴴ (by simpa only [Matrix.conjTranspose_conjTranspose] using hg) r s
  simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hSum
  have hSum' : gBlk g r q * (gBlk g s q)ᴴ + gBlk g r t * (gBlk g s t)ᴴ =
      (if r = s then 1 else 0) := by
    fin_cases q <;> fin_cases t <;> simp_all [Fin.sum_univ_two, add_comm]
  let x : ℂ := (if r = s then 1 else 0) - z
  have hRow : gBlk g r t * (gBlk g s t)ᴴ = x • 1 := by
    rw [hq'] at hSum'
    apply eq_sub_of_add_eq' at hSum'
    rw [hSum']
    change _ = ((if r = s then (1 : ℂ) else 0) - z) • (1 : CMatrix M M)
    rw [sub_smul]
    split <;> simp
  have h := congrArg (fun X : CMatrix M M => (V t)ᴴ * X * V t) (hEq r s t)
  have hCancel (X : CMatrix M M) : (V t)ᴴ * (V t * X) = X := by
    rw [← Matrix.mul_assoc, hV, one_mul]
  rw [hRow] at h
  simp only [Matrix.mul_smul, Matrix.smul_mul, mul_one, Matrix.mul_assoc, hCancel,
    hV, mul_one] at h
  exact ⟨x, h.symm⟩

/-- On either a bipartite or a non-bipartite connected strict shadow, a
passive subgroup with spanning rays and nonzero singular Hermitian probes
has an arbitrary-word PPT return. The opposite-site gate and observable
may be chosen separately for each passive gate and its adjoint. -/
theorem ctx_diagonal_ppt_of_passive_siteA_singular_probes_with_spanning_rays
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧
      ∃ (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
        (u : Qubit → (Qubit × B) → Qubit → ℂ) (Q : CMatrix Qubit Qubit),
        Q.IsHermitian ∧ (∀ t, (V t)ᴴ * V t = 1) ∧
        (∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1) ∧
        (∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r)) ∧
        (∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r))) ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        let P := ∑ r : Qubit, ∑ s : Qubit, Q s r • R.submatrix (fun t => (t,r)) (fun t => (t,s))
        P ≠ 0 ∧ ¬ IsUnit P)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
      (t r s : Qubit) : ∃ z : ℂ, (gBlk g r t)ᴴ * gBlk g s t = z • 1 := by
    obtain ⟨h, hh, V, u, Q, hQ, hV, hNorm, hBlk, hIndependent, hProbe⟩ := hProbes g hg
    obtain ⟨q, hq⟩ := ctx_passive_singular_probe_scalar_on_one_column ctx H hH hDiag hConn a b hab
      hKern w hω g h hg hh V u hV hNorm hBlk hIndependent Q hQ hProbe
    have hUnit := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    exact passive_grams_of_one_scalar_column g (mul_eq_one_comm.mp hUnit) V u hV hBlk q hq t r s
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


omit [Nonempty B] in
private theorem monomial_fibre_probe
    (ω : CMatrix Path Path) (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (π : Equiv.Perm (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit)
    (hg : ∀ r s i j, g (r,i) (s,j) = if i = π j then U j r s else 0)
    (i j : (Qubit × B)) (rB sB : Qubit) :
    let E (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (k l : (Qubit × B)) : CMatrix Qubit Qubit :=
      (partialTraceRight (W * (ω ⊗ₖ matUnit l k) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))
    E (localLiftB h * localLiftA g) i j =
      U j * E (localLiftB h) (π i) (π j) * (U i)ᴴ := by
  intro E
  let d : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
    Matrix.of fun r s => if r.2 = s.2 then U s.2 r.1 s.1 else 0
  let hπ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)) :=
    Matrix.of fun r s => h r (s.1, π s.2)
  have hProd : localLiftB h * localLiftA g = localLiftB hπ * localLiftA d := by
    ext ⟨⟨r,t⟩,k⟩ ⟨⟨s,v⟩,l⟩
    change (localLiftB h * localLiftA g) ((r,t),k) ((s,v),l) =
      (localLiftB hπ * localLiftA d) ((r,t),k) ((s,v),l)
    rw [HeadlineShadowGQuantumB2FourVertexClose.localLiftB_mul_localLiftA_apply,
      HeadlineShadowGQuantumB2FourVertexClose.localLiftB_mul_localLiftA_apply]
    simp [Matrix.mul_apply, gBlk, hg, d, hπ, mul_ite]
  have hBlk (r s : Qubit) : gBlk d r s = Matrix.diagonal (fun k => U k r s) := by
    ext k l
    by_cases he : k = l
    · subst l
      simp [d, gBlk]
    · simp [d, gBlk, he]
  have hE : E (localLiftB hπ) i j = E (localLiftB h) (π i) (π j) := by
    ext r s
    change partialTraceRight (localLiftB hπ * (ω ⊗ₖ matUnit j i) * (localLiftB hπ)ᴴ)
        (r,rB) (s,sB) =
      partialTraceRight (localLiftB h * (ω ⊗ₖ matUnit (π j) (π i)) * (localLiftB h)ᴴ)
        (r,rB) (s,sB)
    rw [output_matUnit_entry, output_matUnit_entry]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => ?_
    rcases p with ⟨p₁,p₂⟩
    rcases q with ⟨q₁,q₂⟩
    simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply, hπ, Matrix.of_apply]
  rw [hProd, ← hE]
  exact output_matUnit_fibre_composition ω d hπ U hBlk i j rB sB

private theorem monomial_fibre_unitary
    {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hUnit : gᴴ * g = 1)
    (π : Equiv.Perm M) (U : M → CMatrix Qubit Qubit)
    (hg : ∀ r s i j, g (r,i) (s,j) = if i = π j then U j r s else 0)
    (i : M) : (U i)ᴴ * U i = 1 := by
  ext r s
  have he := congrFun (congrFun hUnit (r,i)) (s,i)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Fintype.sum_prod_type, hg, Matrix.one_apply, Prod.mk.injEq, and_true] at he ⊢
  simpa only [apply_ite star, star_zero, ite_mul, mul_ite, zero_mul, mul_zero,
    ite_self, Finset.sum_ite_eq', Finset.mem_univ, if_true] using he

/-- Contract the site-B indices of a two-qubit probe with an observable. -/
def contractSiteB (Q : CMatrix Qubit Qubit) (R : CMatrix Path Path) :
    CMatrix Qubit Qubit :=
  ∑ r : Qubit, ∑ s : Qubit, Q s r • R.submatrix (fun t => (t,r)) (fun t => (t,s))

/-- A full-rank single-site probe forces product-locality of every admitted
site-A letter that transports the mediator by a qubit-independent
permutation. The permutation need not itself be separately admitted.
The preparation may be any separable matrix, including mixed product and
rank-two Type II preparations. -/
theorem ctx_ppt_of_mediator_monomial_siteA_invertible_cross_probe
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (Q : CMatrix Qubit Qubit)
    (hProbe : IsUnit (contractSiteB Q (partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ))))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ g, LocalLetter.siteA g ∈ word →
      ∃ (π : Equiv.Perm (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
        ∀ r s i j, g (r,i) (s,j) = if i = π j then U j r s else 0)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply isPSDProductSum_ppt
  apply HeadlineShadowGQuantumB2FourVertexClose.oneSite_productLocalA_sep _
    (isPSDProductSum_of_separable ctx.hSep) word ?_ ρM hρM
  intro g hg
  obtain ⟨π, U, hU⟩ := hMono g hg
  have hgG := hMem (.siteA g) hg
  have hGl := localLiftA_unitary_left g (ctx.hG_unit _ hgG).1
  have hUl (i : Qubit × B) := monomial_fibre_unitary g hGl π U hU i
  have hUnit (i : Qubit × B) : IsUnit (U i)ᴴ :=
    IsUnit.of_mul_eq_one _ (hUl i)
  have hUnit' (i : Qubit × B) : IsUnit (U i) :=
    IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp (hUl i))
  let E (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (i j : Qubit × B) :
      CMatrix Qubit Qubit :=
    contractSiteB Q (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ))
  let L := localLiftB h
  let W := L * localLiftA g
  let P := E L a b
  have hP : IsUnit P := hProbe
  have hW : W ∈ ctx.G := ctx.hG_mul _ hh _ hgG
  have hNeq (i j : Qubit × B) (hij : H i j ≠ 0) : i ≠ j :=
    fun e => hij (e ▸ hDiag j)
  have hE (A : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hA : A ∈ ctx.G)
      (i j k l : Qubit × B) (hij : i ≠ j) (hkl : k ≠ l) :
      H k l • E A i j = H i j • E A k l := by
    simp only [E, contractSiteB, Finset.smul_sum, smul_comm (H k l), smul_comm (H i j)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext x y
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern A hA i j k l hij hkl (x,r) (y,s)
  have hAct (i j : Qubit × B) : E W i j = U j * E L (π i) (π j) * (U i)ᴴ := by
    simp only [E, contractSiteB, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ =>
      congrArg (Q s r • ·) (monomial_fibre_probe ctx.ω.matrix g h π U hU i j r s)
  have hRef : E W a b ≠ 0 := by
    intro hz
    let i := π.symm a
    let j := π.symm b
    have hij : i ≠ j := fun he => hNeq a b hab (π.symm.injective he)
    have he := hE W hW i j a b hij (hNeq a b hab)
    rw [hz, smul_zero] at he
    have he' := smul_right_injective (CMatrix Qubit Qubit) hab
      (he.trans (smul_zero (H a b)).symm)
    have hu : IsUnit (E W i j) := by
      rw [hAct]
      change IsUnit (U j * E L (π (π.symm a)) (π (π.symm b)) * (U i)ᴴ)
      rw [π.apply_symm_apply, π.apply_symm_apply]
      exact ((hUnit' j).mul hP).mul (hUnit i)
    exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hu))
      (by rw [he']; exact Matrix.det_zero ⟨0⟩)
  let ratio (i j : Qubit × B) := H (π i) (π j) / H a b
  have hWref (i j : Qubit × B) (hij : i ≠ j) :
      E W i j = ratio i j • (U j * P * (U i)ᴴ) := by
    have he := hE L hh (π i) (π j) (a) (b) (π.injective.ne hij) (hNeq a b hab)
    have he' : E L (π i) (π j) = ratio i j • P := by
      apply smul_right_injective (CMatrix Qubit Qubit) hab
      change H a b • E L (π i) (π j) = H a b • (ratio i j • P)
      rw [smul_smul]
      simpa [ratio, mul_div_cancel₀ _ hab] using he
    rw [hAct, he', Matrix.mul_smul, Matrix.smul_mul]
  have hRatioNe (i j : Qubit × B) (hij : H i j ≠ 0) : ratio i j ≠ 0 := by
    intro h0
    have he := hE W hW i j a b (hNeq i j hij) (hNeq a b hab)
    rw [hWref i j (hNeq i j hij), h0, zero_smul, smul_zero] at he
    exact (smul_ne_zero hij hRef) he.symm
  let ray (i : Qubit × B) : Set (CMatrix Qubit Qubit) :=
    Set.range (fun z : ℂ => z • U i)
  have hConstant := constant_column_of_distance_two H hH hConn a b c hab hbc hca ray (by
    intro i j k hij hik
    have he := hE W hW i j i k (hNeq i j hij) (hNeq i k hik)
    rw [hWref i j (hNeq i j hij), hWref i k (hNeq i k hik), smul_smul, smul_smul] at he
    simp only [← Matrix.smul_mul] at he
    have hEq := hP.mul_right_cancel ((hUnit i).mul_right_cancel he)
    let x := H i k * ratio i j
    let y := H i j * ratio i k
    change x • U j = y • U k at hEq
    have hx := mul_ne_zero hik (hRatioNe i j hij)
    have hy := mul_ne_zero hij (hRatioNe i k hik)
    ext A
    change (∃ z : ℂ, z • U j = A) ↔ (∃ z : ℂ, z • U k = A)
    constructor
    · rintro ⟨z,rfl⟩
      refine ⟨z * x⁻¹ * y, ?_⟩
      rw [← smul_smul, ← hEq, smul_smul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    · rintro ⟨z,rfl⟩
      refine ⟨z * y⁻¹ * x, ?_⟩
      rw [← smul_smul, hEq, smul_smul, mul_assoc, inv_mul_cancel₀ hy, mul_one])
  have hScalar (i : Qubit × B) : ∃ z : ℂ, U i = z • U a := by
    have hMem' : U i ∈ ray i := ⟨1, one_smul ℂ _⟩
    rw [hConstant i a] at hMem'
    obtain ⟨z,hz⟩ := hMem'
    exact ⟨z,hz.symm⟩
  choose z hz using hScalar
  refine ⟨U a, Matrix.of (fun i j => if i = π j then z j else 0), ?_⟩
  ext ⟨r,i⟩ ⟨s,j⟩
  simp only [hU, Matrix.kroneckerMap_apply, Matrix.of_apply, hz j, Matrix.smul_apply,
    smul_eq_mul, mul_ite, mul_zero, mul_comm (z j)]


open HeadlineShadowGQuantumB2FourVertexCore
  (ActiveSliceForm orthQubitVec localA_r2_typeI_adj_slice_grams_in_L)
open HeadlineShadowGQuantumB2FourVertexClose
  (ActiveSliceFormGen invSectorP invSectorP_herm invSectorP_idem invSectorP_orth)
open HeadlineShadowGQuantumB2ShiftedAndR2Close (twoSite_phiB_extract)
open HeadlineShadowGQuantumB2Ge3Complete (beta_adj_grams_unitary_scaled)
open private affine_commutant_of_nondiag_shadow beta_cross_row_form weightedSignedC4_connected
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Closure

private theorem shadow_of_commuting_scaled_unitary
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H R D : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (hR : InStrictB2L H R) (hRD : InStrictB2L H (R * D))
    (hComm : Commute R D) (c : ℂ) (hc : c ≠ 0) (hUnit : Rᴴ * R = c • 1) :
    InStrictB2L H D := by
  have hLeft : (c⁻¹ • Rᴴ) * R = 1 := by
    rw [Matrix.smul_mul, hUnit, smul_smul, inv_mul_cancel₀ hc, one_smul]
  have hOne : InStrictB2L H 1 := ⟨fun _ => 1, 0, by simp⟩
  by_cases hRoff : ∃ i j, i ≠ j ∧ R i j ≠ 0
  · obtain ⟨a,b,hAB⟩ := affine_commutant_of_nondiag_shadow H R (R * D) hConn
      hR hRD hRoff ((Commute.refl R).mul_left hComm.symm)
    have he := congrArg (fun A : CMatrix M M => (c⁻¹ • Rᴴ) * A) hAB
    simp only [← Matrix.mul_assoc, hLeft, one_mul, Matrix.mul_add, Matrix.mul_smul,
      mul_one] at he
    rw [he]
    exact inStrictB2L_add
      (inStrictB2L_smul _ (inStrictB2L_smul _ (inStrictB2L_conjTranspose hH hR)))
      (inStrictB2L_smul _ hOne)
  by_cases hRDoff : ∃ i j, i ≠ j ∧ (R * D) i j ≠ 0
  · obtain ⟨a,b,hAB⟩ := affine_commutant_of_nondiag_shadow H (R * D) R hConn
      hRD hR hRDoff ((Commute.refl R).mul_right hComm)
    have hB : b = 0 := by
      obtain ⟨i,j,hij,hn⟩ := hRDoff
      have hz : R i j = 0 := by
        by_contra h
        exact hRoff ⟨i,j,hij,h⟩
      have he := congrFun (congrFun hAB i) j
      simp only [hz, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply_ne hij,
        smul_eq_mul, mul_zero, zero_add] at he
      exact (mul_eq_zero.mp he.symm).resolve_right hn
    have hA : R = a • 1 := by simpa [hB] using hAB
    have ha : a ≠ 0 := by
      intro hz
      rw [hz, zero_smul] at hA
      rw [hA, mul_zero] at hLeft
      exact zero_ne_one hLeft
    have he : R * D = a • D := by rw [hA, Matrix.smul_mul, one_mul]
    rw [he] at hRD
    simpa only [smul_smul, inv_mul_cancel₀ ha, one_smul] using inStrictB2L_smul a⁻¹ hRD
  have hDiag (A : CMatrix M M) (hA : ¬ ∃ i j, i ≠ j ∧ A i j ≠ 0) :
      A = Matrix.diagonal (fun i => A i i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ hij]
      by_contra hn
      exact hA ⟨i,j,hij,hn⟩
  have he : D = (c⁻¹ • Rᴴ) * (R * D) := by rw [← Matrix.mul_assoc, hLeft, one_mul]
  let d := fun i => R i i
  let e := fun i => (R * D) i i
  have hDiagR : R = Matrix.diagonal d := hDiag R hRoff
  have hDiagRD : R * D = Matrix.diagonal e := hDiag _ hRDoff
  rw [hDiagRD, hDiagR, Matrix.diagonal_conjTranspose, Matrix.smul_mul,
    Matrix.diagonal_mul_diagonal] at he
  rw [he]
  exact inStrictB2L_smul _ ⟨fun i => star (d i) * e i, 0, by simp⟩

private theorem active_commuting_row_intertwines
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hW : Commute G F.W) (r t : Qubit) :
    (F.V0 * G * F.V0ᴴ) * gBlk g r t = gBlk g r t * G := by
  have hP (q : Qubit) : Commute G (invSectorP G q) := by
    fin_cases q
    · exact ((Commute.one_right G).add_right (Commute.refl G)).smul_right _
    · exact ((Commute.one_right G).sub_right (Commute.refl G)).smul_right _
  have hMove (X : CMatrix M M) (hX : Commute G X) :
      (F.V0 * G * F.V0ᴴ) * (F.V0 * X) = (F.V0 * X) * G := by
    have hCancel : F.V0ᴴ * (F.V0 * X) = X := by
      rw [← Matrix.mul_assoc, F.hV0_l, one_mul]
    simp only [Matrix.mul_assoc, hCancel, hX.eq]
  have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
  rcases ht with rfl | rfl
  · rw [F.hBlk0]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, hMove _ (hP 0),
      hMove _ (hP 1)]
  · rw [F.hBlk1]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_assoc F.V0 (invSectorP G 0) F.W, Matrix.mul_assoc F.V0 (invSectorP G 1) F.W,
      hMove _ ((hP 0).mul_right hW), hMove _ ((hP 1).mul_right hW)]

private theorem active_commuting_row_cross_neg
    {M : Type*} [Fintype M] [DecidableEq M]
    (G : CMatrix M M) (hG : G.IsHermitian) (hGs : G * G = 1)
    (g : CMatrix (Qubit × M) (Qubit × M)) (F : ActiveSliceFormGen G g)
    (hW : ∀ i, Commute F.Wᴴ (invSectorP G i)) :
    gBlk g 1 0 * (gBlk g 1 1)ᴴ = -(gBlk g 0 0 * (gBlk g 0 1)ᴴ) := by
  let P := invSectorP G 0
  let N := invSectorP G 1
  have hPP : P * P = P := invSectorP_idem G hGs 0
  have hNN : N * N = N := invSectorP_idem G hGs 1
  have hPN : P * N = 0 := invSectorP_orth G hGs 0 1 (by decide)
  have hNP : N * P = 0 := invSectorP_orth G hGs 1 0 (by decide)
  rw [show gBlk g 0 0 * (gBlk g 0 1)ᴴ =
      F.V0 * (((-(F.u0p 0 * F.u0p 1)) • P + (-(F.u0m 0 * F.u0m 1)) • N) * F.Wᴴ) * F.V0ᴴ
      from beta_cross_row_form G hG hGs g F fun i => (hW i).eq]
  rw [F.hBlk0 1, F.hBlk1 1]
  simp only [orthQubitVec, Matrix.cons_val_one, Matrix.cons_val_zero,
    Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    star_star, (invSectorP_herm G hG 0).eq, (invSectorP_herm G hG 1).eq,
    Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hFour (X Y : CMatrix M M) (he : Commute F.Wᴴ Y) :
      (F.V0 * X) * (F.Wᴴ * (Y * F.V0ᴴ)) = F.V0 * ((X * Y) * F.Wᴴ) * F.V0ᴴ := by
    simp only [Matrix.mul_assoc, ← he.eq]
  rw [hFour P P (hW 0), hFour P N (hW 1), hFour N P (hW 0), hFour N N (hW 1)]
  simp only [hPP, hPN, hNP, hNN, Matrix.zero_mul, Matrix.mul_zero,
    smul_zero, add_zero, zero_add]
  module

private theorem commuting_adjoint_sector
    {M : Type*} [Fintype M] [DecidableEq M]
    (G W : CMatrix M M) (hG : G.IsHermitian) (hW : Commute G W) (q : Qubit) :
    Commute Wᴴ (invSectorP G q) := by
  have he : Commute Wᴴ G := by
    simpa only [Matrix.conjTranspose_mul, hG.eq] using congrArg Matrix.conjTranspose hW.eq
  fin_cases q
  · exact ((Commute.one_right Wᴴ).add_right he).smul_right _
  · exact ((Commute.one_right Wᴴ).sub_right he).smul_right _

/-- The off-diagonal adjoint probe recovers the transported involution
when the two conditional contrasts differ. The diagonal adjoint probes
can both vanish in this case, including at balanced marginals. -/
theorem ctx_commuting_beta_transport_in_shadow_of_unequal_contrasts
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω_diag : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (G : CMatrix (Qubit × B) (Qubit × B)) (hGh : G.IsHermitian) (hGs : G * G = 1)
    (Fg : ActiveSliceFormGen G g) (hipA : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (hGg : Commute G Fg.W)
    (Fh : ActiveSliceFormGen G h) (hipB : ‖vecIP Fh.u0p Fh.u0m‖ < 1)
    (hGhW : Fh.Wᴴ * G * Fh.W = G)
    (hR : InStrictB2L H (gBlk g 0 0 * (gBlk g 0 1)ᴴ))
    (hContrast : w (0,0) - w (0,1) ≠ w (1,0) - w (1,1)) :
    InStrictB2L H (Fg.V0 * G * Fg.V0ᴴ) := by
  let D := Fg.V0 * G * Fg.V0ᴴ
  let R := gBlk g 0 0 * (gBlk g 0 1)ᴴ
  have hD : Dᴴ = D := by simp [D, Matrix.conjTranspose_mul, hGh.eq, Matrix.mul_assoc]
  have hInt (r t : Qubit) : D * gBlk g r t = gBlk g r t * G :=
    active_commuting_row_intertwines G g Fg hGg r t
  have hInt' (r t : Qubit) : (gBlk g r t)ᴴ * D = G * (gBlk g r t)ᴴ := by
    simpa only [Matrix.conjTranspose_mul, hD, hGh.eq] using congrArg Matrix.conjTranspose (hInt r t)
  have hComm : Commute R D := by
    show R * D = D * R
    simp only [R, Matrix.mul_assoc, hInt']
    rw [← Matrix.mul_assoc, ← hInt, Matrix.mul_assoc]
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  have hCross := twoSite_phiB_extract ctx H hDiag hNe hKern w hω_diag gᴴ h hAdj hh G hGh hGs Fh hipB 1 0
  dsimp only at hCross
  simp only [gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose, hGhW, ← sub_smul,
    Matrix.mul_smul, Matrix.smul_mul] at hCross
  have hNeg : gBlk g 1 0 * (gBlk g 1 1)ᴴ = -R :=
    active_commuting_row_cross_neg G hGh hGs g Fg (commuting_adjoint_sector G Fg.W hGh hGg)
  have hRewrite (r : Qubit) : gBlk g r 0 * G * (gBlk g r 1)ᴴ =
      (gBlk g r 0 * (gBlk g r 1)ᴴ) * D := by
    simp only [Matrix.mul_assoc, hInt']
  rw [hRewrite, hRewrite, hNeg, Matrix.neg_mul, smul_neg, ← sub_eq_add_neg, ← sub_smul] at hCross
  let contrast : ℂ := (((w (0,0) - w (0,1)) - (w (1,0) - w (1,1)) : ℝ) : ℂ)
  have hNeContrast : contrast ≠ 0 := Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hContrast)
  have hCross' : InStrictB2L H (contrast • (R * D)) := by
    simpa only [contrast, Complex.ofReal_sub] using hCross
  have hRD : InStrictB2L H (R * D) := by
    simpa only [smul_smul, inv_mul_cancel₀ hNeContrast, one_smul] using
      inStrictB2L_smul contrast⁻¹ hCross'
  have hgl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨hc, hScaled, _⟩ :=
    beta_adj_grams_unitary_scaled G hGh hGs g hgl (mul_eq_one_comm.mp hgl) Fg hipA hBeta
  exact shadow_of_commuting_scaled_unitary H R D hH hConn hR hRD hComm _
    (Complex.ofReal_ne_zero.mpr hc.ne') hScaled


open HeadlineShadowGQuantumB2ConnectedGe3 (tiltedGt tiltedP tiltedP_zero tiltedP_one weightedSignedC4_involution_dichotomy)

private theorem weightedSignedC4_commuting_beta_false_of_transported_axis
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (B0 B1 : CMatrix Qubit Qubit)
    (hIndep : ∀ c0 c1 : ℂ, c0 • B0 + c1 • B1 = 0 → c0 = 0 ∧ c1 = 0)
    (hω_r2 : ∀ a1 b1 a2 b2 : Qubit, ctx.ω.matrix (a1,b1) (a2,b2) =
      if a1 = a2 then (if a1 = 0 then B0 b1 b2 else B1 b1 b2) else 0)
    (p0 p1 : ℝ) (hp0 : 0 < p0) (hp1 : 0 < p1) (hpSum : p0 + p1 = 1)
    (hMargA : ∀ a1 a2 : Qubit, matterMarginalA ctx.ω.matrix a1 a2 =
      if a1 = a2 then (if a1 = 0 then (p0 : ℂ) else (p1 : ℂ)) else 0)
    (G : CMatrix (Qubit × B) (Qubit × B)) (hGh : G.IsHermitian) (hGs : G * G = 1)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (Fg : ActiveSliceFormGen G g) (hipA : ‖vecIP Fg.u0p Fg.u0m‖ < 1)
    (hBeta : ‖Fg.u0p 0‖ ^ 2 = ‖Fg.u0m 0‖ ^ 2)
    (hComm : Commute G Fg.W)
    (hVnative : InStrictB2L H (Fg.V0 * G * Fg.V0ᴴ))
    (ct st : ℝ) (hct : ct ^ 2 + st ^ 2 = 1) (hst : st ≠ 0)
    (hAxis : C.toCanon G = tiltedGt C.cs C.sn ct st) :
    False := by
  let Hc := weightedSignedC4H C.cs C.sn
  let D := C.toCanon G
  let V := C.toCanon Fg.V0
  let W := C.toCanon Fg.W
  let s (i : Fin 4) : ℝ := ct * if i.val < 2 then 1 else -1
  have hOne : C.toCanon (1 : CMatrix (Qubit × B) (Qubit × B)) = 1 := by
    unfold WeightedSignedC4Gauge.toCanon
    rw [Matrix.submatrix_one_equiv, Matrix.mul_one, C.diag_unitary_left]
  have hV_l : Vᴴ * V = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, Fg.hV0_l, hOne]
  have hV_r : V * Vᴴ = 1 := mul_eq_one_comm.mp hV_l
  have hW_l : Wᴴ * W = 1 := by rw [← C.toCanon_conjTranspose, ← C.toCanon_mul, Fg.hW_l, hOne]
  have hW_r : W * Wᴴ = 1 := mul_eq_one_comm.mp hW_l
  have hCommCan : Commute Wᴴ D := by
    have hNative : Commute Fg.Wᴴ G := by
      simpa only [Matrix.conjTranspose_mul, hGh.eq] using congrArg Matrix.conjTranspose hComm.eq
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose] using congrArg C.toCanon hNative.eq
  have hConj' : Wᴴ * D * W = D := by rw [hCommCan.eq, Matrix.mul_assoc, hW_l, Matrix.mul_one]
  have hDiagS : Matrix.diagonal (fun i => (s i : ℂ)) = (ct : ℂ) • weightedSignedC4Zbip := by
    ext i j
    by_cases h : i = j
    · subst j
      fin_cases i <;> simp [s, weightedSignedC4Zbip]
    · simp [Matrix.diagonal_apply_ne _ h, weightedSignedC4Zbip]
  have hDef : D = Matrix.diagonal (fun i => (s i : ℂ)) + (st : ℂ) • Hc := by
    rw [show D = tiltedGt C.cs C.sn ct st from hAxis, hDiagS]
    rfl
  have hAnti : Matrix.diagonal (fun i => (s i : ℂ)) * Hc +
      Hc * Matrix.diagonal (fun i => (s i : ℂ)) = 0 := by
    rw [hDiagS, Matrix.smul_mul, Matrix.mul_smul, ← smul_add,
      HeadlineShadowGQuantumB2ConnectedGe3.weightedSignedC4Zbip_anticomm_H, smul_zero]
  have hPlus : C.toCanon (1 + G) = 1 + D := by rw [C.toCanon_add, hOne]
  have hMinus : C.toCanon (1 - G) = 1 - D := by
    simp only [sub_eq_add_neg, ← neg_one_smul ℂ G, ← neg_one_smul ℂ D, C.toCanon_add, C.toCanon_smul, hOne]
    rfl
  have hP₀ : C.toCanon (invSectorP G 0) = ((1 / 2 : ℝ) : ℂ) • (1 + D) := by
    change C.toCanon (((1 / 2 : ℝ) : ℂ) • (1 + G)) = _
    rw [C.toCanon_smul, hPlus]
  have hP₁ : C.toCanon (invSectorP G 1) = ((1 / 2 : ℝ) : ℂ) • (1 - D) := by
    change C.toCanon (((1 / 2 : ℝ) : ℂ) • (1 - G)) = _
    rw [C.toCanon_smul, hMinus]
  let F : ActiveSliceForm Hc (C.toCanonLocal g) :=
    { s0 := s, γ0 := st, ρ0 := 1, hρ0_pos := by norm_num, hγ0_ne := hst
      hAnti := hAnti, Gtilde := D
      hGtilde_def := by simpa only [inv_one, Complex.ofReal_one, one_smul] using hDef
      hGtilde_herm := by
        show Dᴴ = D
        rw [← C.toCanon_conjTranspose, hGh.eq]
      hGtilde_sq := by rw [← C.toCanon_mul, hGs, hOne]
      V0 := V, hV0_l := hV_l, hV0_r := hV_r, W := W, hW_l := hW_l, hW_r := hW_r
      u0p := Fg.u0p, u0m := Fg.u0m, hu0p := Fg.hu0p, hu0m := Fg.hu0m, hip_lt := hipA
      hBlk0 := fun r => by
        rw [C.gBlk_toCanonLocal, Fg.hBlk0, C.toCanon_add, C.toCanon_smul, C.toCanon_smul,
          C.toCanon_mul, C.toCanon_mul, hP₀, hP₁]
      hBlk1 := fun r => by
        rw [C.gBlk_toCanonLocal, Fg.hBlk1, C.toCanon_add, C.toCanon_smul, C.toCanon_smul,
          C.toCanon_mul, C.toCanon_mul, C.toCanon_mul, C.toCanon_mul, hP₀, hP₁]
      hQ1_in_L := by rw [hConj']; exact ⟨_, (st : ℂ), hDef⟩ }
  have hGt : F.Gtilde = tiltedGt C.cs C.sn ct st := hAxis
  have hW (i : Qubit) :
      F.Wᴴ * tiltedP C.cs C.sn ct st i = tiltedP C.cs C.sn ct st i * F.Wᴴ := by
    change Commute Wᴴ (tiltedP C.cs C.sn ct st i)
    have hPlus' : Commute Wᴴ (1 + D) := (Commute.one_right _).add_right hCommCan
    have hMinus' : Commute Wᴴ (1 - D) := (Commute.one_right _).sub_right hCommCan
    fin_cases i
    · change Commute Wᴴ (tiltedP C.cs C.sn ct st 0)
      rw [tiltedP_zero, ← hAxis]
      exact hPlus'.smul_right _
    · change Commute Wᴴ (tiltedP C.cs C.sn ct st 1)
      rw [tiltedP_one, ← hAxis]
      exact hMinus'.smul_right _
  have hVcan : InStrictB2L (weightedSignedC4H C.cs C.sn) (F.V0 * F.Gtilde * F.V0ᴴ) := by
    have hV := (C.inStrictB2L_iff _).mp hVnative
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose] using hV
  have hunit : g * gᴴ = 1 :=
    mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hunitCan : C.toCanonLocal g * (C.toCanonLocal g)ᴴ = 1 := by
    rw [← C.toCanonLocal_conjTranspose, ← C.toCanonLocal_mul, hunit]
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hEq : a = b ∧ i = j
    · obtain ⟨rfl, rfl⟩ := hEq
      simpa [WeightedSignedC4Gauge.toCanonLocal, Matrix.one_apply, Prod.mk.injEq, mul_comm]
        using C.hφ i
    · simp [WeightedSignedC4Gauge.toCanonLocal, Prod.mk.injEq, hEq]
  have hRows (r : Qubit) : InStrictB2L (weightedSignedC4H C.cs C.sn)
      (gBlk (C.toCanonLocal g) r 0 * (gBlk (C.toCanonLocal g) r 1)ᴴ) := by
    obtain ⟨h0,h1⟩ :=
      localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B0 B1 hIndep hω_r2 g hg 1 0
    have hRow : InStrictB2L H (gBlk g r 0 * (gBlk g r 1)ᴴ) := by
      fin_cases r
      · exact h0
      · exact h1
    simpa only [C.toCanon_mul, C.toCanon_conjTranspose, C.gBlk_toCanonLocal] using
      (C.inStrictB2L_iff _).mp hRow
  have hPop (k : Fin 4) :=
    (localA_mixed_diagA_pop_in_L_real ctx H hH hDiag hNe hKern p0 p1 hMargA g hg (C.e k))
  have hPopCanon (k : Fin 4) :
      InStrictB2L (weightedSignedC4H C.cs C.sn)
        ((p0 : ℂ) • (ketBra (fun m => star (gBlk (C.toCanonLocal g) 0 0 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 0 0 k m)) +
                     ketBra (fun m => star (gBlk (C.toCanonLocal g) 1 0 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 1 0 k m))) +
         (p1 : ℂ) • (ketBra (fun m => star (gBlk (C.toCanonLocal g) 0 1 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 0 1 k m)) +
                     ketBra (fun m => star (gBlk (C.toCanonLocal g) 1 1 k m))
                             (fun m => star (gBlk (C.toCanonLocal g) 1 1 k m)))) := by
    obtain ⟨hEq, d, v, hD⟩ := hPop k
    have hCan := (C.inStrictB2L_iff _).mp
      (show InStrictB2L H (compressedEffect ctx.ω.matrix (localLiftA g) (C.e k)) from
        ⟨fun i => (d i : ℂ), (v : ℂ), hD⟩)
    have hKet (r a : Qubit) :
        C.toCanon (ketBra (fun m => star (gBlk g r a (C.e k) m))
                          (fun m => star (gBlk g r a (C.e k) m))) =
        ketBra (fun i => star (gBlk (C.toCanonLocal g) r a k i))
               (fun i => star (gBlk (C.toCanonLocal g) r a k i)) := by
      ext i j
      rw [C.toCanon_apply]
      simp only [WeightedSignedC4Gauge.toCanonLocal, gBlk, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, star_star, star_mul']
      linear_combination -(star (C.φ i) * star (g (r, C.e k) (a, C.e i)) *
        g (r, C.e k) (a, C.e j) * C.φ j) * C.hφ k
    simpa only [hEq, C.toCanon_add, C.toCanon_smul, hKet] using hCan
  exact HeadlineShadowGQuantumB2Ge3Closure.weightedSignedC4_beta_commuting_shadow_transport_false C.cs C.sn ct st C.hcs C.hcs_ne C.hsn_ne
      hct hst (weightedSignedC4_connected C.cs C.sn C.hcs_ne C.hsn_ne) _ hunitCan F hGt
      hBeta hW hRows hVcan p0 p1 hp0 hp1 hpSum hPopCanon


/-- Two commuting transports on the same weighted signed-four-cycle axis
are incompatible. The cross-row probe covers vanishing total contrast. -/
theorem ctx_weightedSignedC4_beta_false_of_two_commuting_transports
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
    (hCommB : L.Wᴴ * (Matrix.diagonal d + γ • H) * L.W = Matrix.diagonal d + γ • H) :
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
  by_cases hTotal : (w (0,0) - w (0,1)) + (w (1,0) - w (1,1)) = 0
  · have hContrast : w (0,0) - w (0,1) ≠ w (1,0) - w (1,1) := by
      intro he
      have h0 : w (0,0) = w (0,1) := by linarith
      have h1 : w (1,0) = w (1,1) := by linarith
      exact hDet (by rw [h0, h1]; ring)
    have hCommA : Commute G F.W := by
      have he := congrArg (fun A : CMatrix (Qubit × B) (Qubit × B) => A * F.W) hComm
      change ((F.W * G) * F.Wᴴ) * F.W = G * F.W at he
      simpa only [Matrix.mul_assoc, F.hW_l, Matrix.mul_one] using he.symm
    have hRows :=
      localA_r2_typeI_adj_slice_grams_in_L ctx H hDiag hNe hKern B₀ B₁ hIndep hType g hg 1 0
    have hReach (i j : Fin 4) : graphReach H (C.e i) (C.e j) := by
      induction weightedSignedC4_connected C.cs C.sn C.hcs_ne C.hsn_ne i j with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        refine .tail ih ⟨C.e.injective.ne huv.1, ?_⟩
        intro he
        have hCan : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
        have hEntry := congrFun (congrFun hCan u) v
        rw [C.toCanon_apply, he, mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul] at hEntry
        exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα) huv.2) hEntry.symm
    have hConn : IsConnectedGraph H := fun i j => by
      simpa only [C.e.apply_symm_apply] using hReach (C.e.symm i) (C.e.symm j)
    have hV := ctx_commuting_beta_transport_in_shadow_of_unequal_contrasts ctx H hH hDiag hNe
      hConn hKern w hω g h hg hh G hGh hGs F hIP hBeta hCommA L hIL hCommB hRows.1 hContrast
    exact weightedSignedC4_commuting_beta_false_of_transported_axis ctx H hH hDiag hNe C hKern
      B₀ B₁ hIndep hType (p 0) (p 1) (hp 0) (hp 1) hpSum hMarg G hGh hGs g hg F hIP hBeta
      hCommA hV ct st hct hst hTilt
  · refine HeadlineShadowGQuantumB2Ge3Closure.ctx_weightedSignedC4_beta_pair_false_of_commuting_transport
      ctx H hH hDiag hNe C hKern w hω B₀ B₁ hIndep hType (p 0) (p 1) (hp 0) (hp 1) hpSum hMarg
      G hGh hGs g h hg hh F hIP hBeta hComm L hIL 1 (Or.inl rfl) ?_ ?_ ct st hct hst hTilt
    · simpa only [Complex.ofReal_one, one_smul] using hCommB
    · exact Or.inr (by simpa only [one_mul] using hTotal)


open private swap_strict_kernel
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Finish

/-- Excludes every signed transport pair on a shared weighted
signed-four-cycle involution axis, including balanced commuting pairs. -/
theorem ctx_weightedSignedC4_beta_false_of_same_axis_signed_transports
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
    (hBetaA : ‖F.u0p 0‖ ^ 2 = ‖F.u0m 0‖ ^ 2)
    (hBetaB : ‖L.u0p 0‖ ^ 2 = ‖L.u0m 0‖ ^ 2)
    (hA : let G := Matrix.diagonal d + γ • H
      F.W * G * F.Wᴴ = G ∨ F.W * G * F.Wᴴ = -G)
    (hB : let G := Matrix.diagonal d + γ • H
      L.Wᴴ * G * L.W = G ∨ L.Wᴴ * G * L.W = -G) :
    False := by
  rcases hA with hA | hA <;> rcases hB with hB | hB
  · exact ctx_weightedSignedC4_beta_false_of_two_commuting_transports
      ctx H hH hDiag C d γ hγ hGh hGs hKern w hw hω hDet g h hg hh F L hIP hIL hBetaA hA hB
  · exact ctx_weightedSignedC4_beta_false_of_commuting_and_flipping_transports
      ctx H hH hDiag C d γ hγ hGh hGs hKern w hw hω hDet g h hg hh F L hIP hIL hBetaA hA hB
  · let w' : Path → ℝ := fun p => w (p.2,p.1)
    have hω' : ctx.swap.ω.matrix = Matrix.diagonal (fun p => (w' p : ℂ)) := by
      ext ⟨r,s⟩ ⟨p,q⟩
      change ctx.ω.matrix (s,r) (q,p) = _
      rw [hω]
      simp only [Matrix.diagonal_apply, Prod.mk.injEq, w', and_comm]
    have hDet' : w' (0,0) * w' (1,1) - w' (0,1) * w' (1,0) ≠ 0 := by
      simpa only [w', mul_comm (w (1,0)) (w (0,1))] using hDet
    have hh' : localLiftA h ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftA h) ∈ ctx.G
      rwa [localLiftA_swap]
    have hg' : localLiftB g ∈ ctx.swap.G := by
      change swapWholeMatrix (localLiftB g) ∈ ctx.G
      rwa [localLiftB_swap]
    let G := Matrix.diagonal d + γ • H
    have hBC : L.W * G * L.Wᴴ = G := by
      calc
        L.W * G * L.Wᴴ = L.W * (L.Wᴴ * G * L.W) * L.Wᴴ := by rw [hB]
        _ = (L.W * L.Wᴴ) * G * (L.W * L.Wᴴ) := by simp only [Matrix.mul_assoc]
        _ = G := by rw [L.hW_r, one_mul, mul_one]
    have hAF : F.Wᴴ * G * F.W = -G := by
      calc
        F.Wᴴ * G * F.W = -(F.Wᴴ * (-G) * F.W) := by simp
        _ = -(F.Wᴴ * (F.W * G * F.Wᴴ) * F.W) := by rw [hA]
        _ = -((F.Wᴴ * F.W) * G * (F.Wᴴ * F.W)) := by simp only [Matrix.mul_assoc]
        _ = -G := by rw [F.hW_l, one_mul, mul_one]
    exact ctx_weightedSignedC4_beta_false_of_commuting_and_flipping_transports
      ctx.swap H hH hDiag C d γ hγ hGh hGs (swap_strict_kernel ctx H hKern) w'
      (fun p => hw (p.2,p.1)) hω' hDet' h g hh' hg' L F hIL hIP hBetaB hBC hAF
  · exact ctx_weightedSignedC4_beta_false_of_two_sector_flips
      ctx H hH hDiag hSq hConn C d γ hγ hGh hGs hKern w hw hω hDet g h hg hh F L hIP hIL hBetaA hA hB

private theorem qubit_collinear_of_singular
    (x y : Qubit → ℂ) (hx : x ≠ 0)
    (hSingular : ¬ IsUnit (Matrix.of (fun r q : Qubit => if q = 0 then x r else y r))) :
    ∃ z : ℂ, y = z • x := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
    Matrix.det_fin_two] at hSingular
  have hd : x 0 * y 1 = y 0 * x 1 := by
    apply sub_eq_zero.mp
    simpa only [Matrix.of_apply, Fin.zero_ne_one, Ne.symm Fin.zero_ne_one, ↓reduceIte] using hSingular
  by_cases h0 : x 0 = 0
  · have h1 : x 1 ≠ 0 := by
      intro h1
      apply hx
      funext k
      fin_cases k
      · exact h0
      · exact h1
    have hy0 : y 0 = 0 := by
      rw [h0, zero_mul] at hd
      exact (mul_eq_zero.mp hd.symm).resolve_right h1
    refine ⟨y 1 / x 1, ?_⟩
    funext k
    fin_cases k
    · change y 0 = (y 1 / x 1) * x 0
      rw [h0, hy0, mul_zero]
    · exact (div_mul_cancel₀ _ h1).symm
  · refine ⟨y 0 / x 0, ?_⟩
    funext k
    fin_cases k
    · exact (div_mul_cancel₀ _ h0).symm
    · change y 1 = (y 0 / x 0) * x 1
      apply mul_left_cancel₀ h0
      rw [hd, ← mul_assoc, mul_div_cancel₀ _ h0]

/-- If a passive two-site block probe is nonzero on a connected shadow,
the two transported rays must span the qubit at some mediator label. -/
theorem ctx_passive_nonzero_probe_has_spanning_fibre
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B))
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hNorm : ∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1)
    (hBlk : ∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r))
    (rB sB : Qubit)
    (hProbe :
      let W := localLiftB h * localLiftA g
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0) :
    ∃ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r)) := by
  by_contra! hSingular
  let W := localLiftB h * localLiftA g
  let E (i j : Qubit × B) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
  let U (i : Qubit × B) : CMatrix Qubit Qubit := Matrix.of (fun r t => u t i r)
  let K (q : Qubit) := (V q)ᴴ *
    (∑ p : Qubit, (w (q,p) : ℂ) • ((gBlk h sB p)ᴴ * gBlk h rB p)) * V q
  change E a b ≠ 0 at hProbe
  have hFactor (i j : Qubit × B) :
      E i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ := by
    simp only [E, hω]
    exact passive_edge_probe_factorization w g h V u hBlk rB sB i j
  have hCollinear (i : Qubit × B) : ∃ z : ℂ, u 1 i = z • u 0 i := by
    have hne : u 0 i ≠ 0 := by
      intro he
      simpa [he] using hNorm 0 i
    have hU : Matrix.of (fun r q : Qubit => if q = 0 then u 0 i r else u 1 i r) = U i := by
      ext r q
      fin_cases q <;> simp [U]
    apply qubit_collinear_of_singular _ _ hne
    rw [hU]
    exact hSingular i
  choose z hz using hCollinear
  obtain ⟨r₀,t,hv⟩ : ∃ r₀ t, E a b r₀ t ≠ 0 := by
    by_contra! h
    apply hProbe
    ext r s
    exact h r s
  let v (r : Qubit) := E a b r t
  have hW := ctx.hG_mul _ hh _ hg
  have hNeq (i j : Qubit × B) (hij : H i j ≠ 0) : i ≠ j :=
    fun e => hij (e ▸ hDiag j)
  have hNeighbor (j : Qubit × B) : ∃ i, H i j ≠ 0 := by
    induction hConn b j with
    | refl => exact ⟨a,hab⟩
    | @tail i j _ he _ => exact ⟨i, he.2⟩
  have hRay (j : Qubit × B) (r s : Qubit) : v r * u 0 j s = v s * u 0 j r := by
    obtain ⟨i, hij⟩ := hNeighbor j
    have hEq (p : Qubit) : H i j * v p = H a b * E i j p t :=
      (ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j a b
        (hNeq i j hij) (hNeq a b hab) (p,rB) (t,sB)).symm
    have hForm (p : Qubit) :
        E i j p t = u 0 j p * (K 0 i j * star (u 0 i t) + z j * K 1 i j * star (u 1 i t)) := by
      rw [hFactor, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, U, Matrix.of_apply,
        Fin.sum_univ_two]
      have hEntry : u 1 j p = z j * u 0 j p := congrFun (hz j) p
      rw [hEntry]
      ring
    apply mul_left_cancel₀ hij
    rw [← mul_assoc, ← mul_assoc, hEq, hEq, hForm, hForm]
    ring
  have hGate (r s q : Qubit) (i j : Qubit × B) :
      v r * g (s,i) (q,j) = v s * g (r,i) (q,j) := by
    change v r * gBlk g s q i j = v s * gBlk g r q i j
    rw [hBlk, hBlk, Matrix.mul_diagonal, Matrix.mul_diagonal]
    have h0 := hRay j r s
    have hCases : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hCases with rfl | rfl
    · linear_combination V 0 i j * h0
    · have hs : u 1 j s = z j * u 0 j s := congrFun (hz j) s
      have hr : u 1 j r = z j * u 0 j r := congrFun (hz j) r
      change v r * (V 1 i j * u 1 j s) = v s * (V 1 i j * u 1 j r)
      rw [hs, hr]
      linear_combination (V 1 i j * z j) * h0
  have hUnit : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hRow (k : Qubit) :
      v 0 * (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (1,b) (k,b) =
      v 1 * (1 : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (0,b) (k,b) := by
    rw [← hUnit, Matrix.mul_apply, Matrix.mul_apply, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ⟨q,j⟩ _ => ?_
    rw [← mul_assoc, ← mul_assoc, hGate]
  have hv0 : v 0 = 0 := by simpa [Matrix.one_apply, Prod.mk.injEq] using hRow 1
  have hv1 : v 1 = 0 := by simpa [Matrix.one_apply, Prod.mk.injEq] using (hRow 0).symm
  apply hv
  change v r₀ = 0
  fin_cases r₀
  · exact hv0
  · exact hv1


/-- The site-B matter response to a mediator matrix unit. This is the
two-index Gram readout prior to contraction with an observable. -/
def siteBMatrixUnitResponse {M : Type*} [Fintype M] [DecidableEq M]
    (τ : CMatrix Qubit Qubit) (h : CMatrix (Qubit × M) (Qubit × M)) (a b : M) :
    CMatrix Qubit Qubit :=
  Matrix.of fun r s => Matrix.trace
    ((∑ p : Qubit, ∑ q : Qubit, τ p q • ((gBlk h s q)ᴴ * gBlk h r p)) * matUnit b a)

private theorem contract_product_probe {M : Type*} [Fintype M] [DecidableEq M]
    (σ τ Q : CMatrix Qubit Qubit)
    (h : CMatrix (Qubit × M) (Qubit × M)) (a b : M) :
    contractSiteB Q (partialTraceRight (localLiftB h * ((σ ⊗ₖ τ) ⊗ₖ matUnit b a) *
      (localLiftB h)ᴴ)) =
      (∑ r : Qubit, ∑ s : Qubit, Q s r * siteBMatrixUnitResponse τ h a b r s) • σ := by
  let A := partialTraceRight (localLiftB h * ((σ ⊗ₖ τ) ⊗ₖ matUnit b a) * (localLiftB h)ᴴ)
  have hBlock (r s : Qubit) : A.submatrix (fun t => (t,r)) (fun t => (t,s)) =
      siteBMatrixUnitResponse τ h a b r s • σ := by
    ext x y
    change A (x,r) (y,s) = _
    dsimp only [A]
    rw [HeadlineShadowGQuantumB2FourVertexClose.partialTraceRight_localLiftB_entry]
    simp only [Matrix.kroneckerMap_apply, mul_smul, ← Finset.smul_sum, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul, siteBMatrixUnitResponse, Matrix.of_apply]
    ring
  change contractSiteB Q A = _
  simp only [contractSiteB, hBlock, smul_smul, Finset.sum_smul]

private theorem two_nonzero_response_coefficients
    (F : Qubit → CMatrix Qubit Qubit)
    (hF : ∀ t, ∃ r s, F t r s ≠ 0) :
    ∃ Q : CMatrix Qubit Qubit, ∀ t, (∑ r : Qubit, ∑ s : Qubit, Q s r * F t r s) ≠ 0 := by
  let L (t : Qubit) (Q : CMatrix Qubit Qubit) := ∑ r : Qubit, ∑ s : Qubit, Q s r * F t r s
  have hSingle (t r s : Qubit) : L t (Matrix.single s r 1) = F t r s := by
    fin_cases r <;> fin_cases s <;> simp [L, Matrix.single]
  have hAdd (t : Qubit) (A B : CMatrix Qubit Qubit) : L t (A + B) = L t A + L t B := by
    simp only [L, Matrix.add_apply, add_mul, Finset.sum_add_distrib]
  obtain ⟨r₀,s₀,h₀⟩ := hF 0
  obtain ⟨r₁,s₁,h₁⟩ := hF 1
  let Q₀ : CMatrix Qubit Qubit := Matrix.single s₀ r₀ 1
  let Q₁ : CMatrix Qubit Qubit := Matrix.single s₁ r₁ 1
  have hQ₀ : L 0 Q₀ ≠ 0 := by rwa [hSingle]
  have hQ₁ : L 1 Q₁ ≠ 0 := by rwa [hSingle]
  change ∃ Q, ∀ t, L t Q ≠ 0
  by_cases hA : L 1 Q₀ = 0
  · by_cases hB : L 0 Q₁ = 0
    · refine ⟨Q₀ + Q₁, fun t => ?_⟩
      have ht : t = 0 ∨ t = 1 := by fin_cases t <;> simp
      rcases ht with rfl | rfl
      · simpa only [hAdd, hB, add_zero] using hQ₀
      · simpa only [hAdd, hA, zero_add] using hQ₁
    · refine ⟨Q₁, fun t => ?_⟩
      fin_cases t
      · exact hB
      · exact hQ₁
  · refine ⟨Q₀, fun t => ?_⟩
    fin_cases t
    · exact hQ₀
    · exact hA

private theorem contract_add (Q : CMatrix Qubit Qubit) (A B : CMatrix Path Path) :
    contractSiteB Q (A + B) = contractSiteB Q A + contractSiteB Q B := by
  ext r s
  simp only [contractSiteB, Matrix.sum_apply, Matrix.smul_apply, Matrix.submatrix_apply,
    Matrix.add_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]

/-- For site-A letters with a common mediator permutation across their
qubit entries, either a mixed product with full-rank A factor and a
nonzero B response, or two independent A rays with a response on each
B slice, supplies the invertible probe for arbitrary-depth PPT. The same
site-B gate is used for both slices but the measured entries may differ. -/
theorem ctx_ppt_of_mediator_monomial_siteA_product_or_two_pure_slices
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (hPrep :
      (∃ σ τ : CMatrix Qubit Qubit, IsUnit σ ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
        ∃ r s, siteBMatrixUnitResponse τ h a b r s ≠ 0) ∨
      ∃ (U : CMatrix Qubit Qubit) (τ : Qubit → CMatrix Qubit Qubit),
        IsUnit U ∧ ctx.ω.matrix =
          ∑ t : Qubit, ketBra (fun r => U r t) (fun r => U r t) ⊗ₖ τ t ∧
        ∀ t, ∃ r s, siteBMatrixUnitResponse (τ t) h a b r s ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ g, LocalLetter.siteA g ∈ word →
      ∃ (π : Equiv.Perm (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
        ∀ r s i j, g (r,i) (s,j) = if i = π j then U j r s else 0)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  suffices hProbe : ∃ Q : CMatrix Qubit Qubit, IsUnit (contractSiteB Q (partialTraceRight
      (localLiftB h * (ctx.ω.matrix ⊗ₖ matUnit b a) * (localLiftB h)ᴴ))) by
    obtain ⟨Q, hQ⟩ := hProbe
    exact ctx_ppt_of_mediator_monomial_siteA_invertible_cross_probe ctx H hH hDiag hConn
      a b c hab hbc hca hKern h hh Q hQ word hMem hMono ρM hρM
  rcases hPrep with ⟨σ,τ,hσ,hω,r,s,hRs⟩ | ⟨U,τ,hU,hω,hResp⟩
  · refine ⟨Matrix.single s r 1, ?_⟩
    rw [hω, contract_product_probe]
    have hCoef :
        (∑ u : Qubit, ∑ v : Qubit, Matrix.single s r (1 : ℂ) v u *
          siteBMatrixUnitResponse τ h a b u v) = siteBMatrixUnitResponse τ h a b r s := by
      fin_cases r <;> fin_cases s <;> simp [Matrix.single, ite_mul]
    rw [hCoef, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hRs)
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hσ))
  obtain ⟨Q,hQ⟩ := two_nonzero_response_coefficients
    (fun t => siteBMatrixUnitResponse (τ t) h a b) hResp
  refine ⟨Q, ?_⟩
  let v (t : Qubit) : Qubit → ℂ := fun r => U r t
  let k (t : Qubit) : ℂ := ∑ r : Qubit, ∑ s : Qubit, Q s r * siteBMatrixUnitResponse (τ t) h a b r s
  rw [hω, Fin.sum_univ_two, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
    HeadlineShadowGQuantumB2R3.partialTraceRight_add, contract_add, contract_product_probe,
    contract_product_probe]
  change IsUnit (k 0 • ketBra (v 0) (v 0) + k 1 • ketBra (v 1) (v 1))
  have hFact : k 0 • ketBra (v 0) (v 0) + k 1 • ketBra (v 1) (v 1) =
      U * Matrix.diagonal k * Uᴴ := by
    ext r s
    rw [Matrix.mul_apply]
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply, v, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      Fin.sum_univ_two]
    ring
  rw [hFact]
  have hAdj : IsUnit Uᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hU))
  have hDiagonal : IsUnit (Matrix.diagonal k) :=
    Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr fun t => isUnit_iff_ne_zero.mpr (hQ t))
  exact (hU.mul hDiagonal).mul hAdj

/-- Native GIE exclusion for the corresponding arbitrary-word PPT return. -/
theorem ctx_diagonal_not_gie_of_passive_siteA_singular_probes_with_spanning_rays
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧
      ∃ (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
        (u : Qubit → (Qubit × B) → Qubit → ℂ) (Q : CMatrix Qubit Qubit),
        Q.IsHermitian ∧ (∀ t, (V t)ᴴ * V t = 1) ∧
        (∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1) ∧
        (∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r)) ∧
        (∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r))) ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        let P := ∑ r : Qubit, ∑ s : Qubit, Q s r • R.submatrix (fun t => (t,r)) (fun t => (t,s))
        P ≠ 0 ∧ ¬ IsUnit P)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_diagonal_ppt_of_passive_siteA_singular_probes_with_spanning_rays
    ctx H hH hDiag hConn a b hab hKern w hw hω hProbes word hMem ρM.matrix ρM.positive

/-- Native GIE exclusion for the corresponding arbitrary-word PPT return. -/
theorem ctx_not_gie_of_mediator_monomial_siteA_product_or_two_pure_slices
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (hPrep :
      (∃ σ τ : CMatrix Qubit Qubit, IsUnit σ ∧ ctx.ω.matrix = σ ⊗ₖ τ ∧
        ∃ r s, siteBMatrixUnitResponse τ h a b r s ≠ 0) ∨
      ∃ (U : CMatrix Qubit Qubit) (τ : Qubit → CMatrix Qubit Qubit),
        IsUnit U ∧ ctx.ω.matrix =
          ∑ t : Qubit, ketBra (fun r => U r t) (fun r => U r t) ⊗ₖ τ t ∧
        ∀ t, ∃ r s, siteBMatrixUnitResponse (τ t) h a b r s ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (hMono : ∀ g, LocalLetter.siteA g ∈ word →
      ∃ (π : Equiv.Perm (Qubit × B)) (U : (Qubit × B) → CMatrix Qubit Qubit),
        ∀ r s i j, g (r,i) (s,j) = if i = π j then U j r s else 0)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_ppt_of_mediator_monomial_siteA_product_or_two_pure_slices
    ctx H hH hDiag hConn a b c hab hbc hca hKern h hh hPrep word hMem hMono ρM.matrix ρM.positive


private theorem qubit_ray_cancel (u v : Qubit → ℂ) (x : ℂ) (hV : v ≠ 0)
    (h : ∀ r, v r = x * u r) : ∃ z : ℂ, z ≠ 0 ∧ u = z • v := by
  have hx : x ≠ 0 := by
    intro hz
    exact hV (funext fun r => by simp [h r, hz])
  refine ⟨x⁻¹, inv_ne_zero hx, ?_⟩
  funext r
  change u r = x⁻¹ * v r
  rw [h r, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem passive_edge_probe_rays
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (E : (Qubit × B) → (Qubit × B) → CMatrix Qubit Qubit)
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (K : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hNorm : ∀ q i, ∑ r, ‖u q i r‖ ^ 2 = 1)
    (hFactor : ∀ i j, E i j =
      Matrix.of (fun r q => u q j r) * Matrix.diagonal (fun q => K q i j) *
        (Matrix.of (fun r q => u q i r))ᴴ)
    (hRef : ∀ i j, H i j ≠ 0 → E i j = (H i j / H a b) • E a b)
    (hE : E a b ≠ 0)
    (v₀ : Qubit × B) (hCollapsed : ¬ IsUnit (Matrix.of (fun r q : Qubit => u q v₀ r))) :
    ∃ v : Qubit → ℂ, v ≠ 0 ∧
      (∀ i, ¬ IsUnit (Matrix.of (fun r q : Qubit => u q i r)) →
        ∀ q, ∃ z : ℂ, z ≠ 0 ∧ u q i = z • v) ∧
      (∀ i j, H i j ≠ 0 → IsUnit (Matrix.of (fun r q : Qubit => u q i r)) →
        IsUnit (Matrix.of (fun r q : Qubit => u q j r)) →
        ∃ q : Qubit, (∃ z : ℂ, z ≠ 0 ∧ u q i = z • v) ∧
          (∃ z : ℂ, z ≠ 0 ∧ u q j = z • v)) := by
  let U (i : Qubit × B) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  have hNeU (q : Qubit) (i : Qubit × B) : u q i ≠ 0 := by
    intro hz
    simpa [hz] using hNorm q i
  have hCollinear (i : Qubit × B) (hi : ¬ IsUnit (U i)) : ∃ z : ℂ, u 1 i = z • u 0 i := by
    have he : Matrix.of (fun r q : Qubit => if q = 0 then u 0 i r else u 1 i r) = U i := by
      ext r q
      fin_cases q <;> simp [U]
    apply qubit_collinear_of_singular _ _ (hNeU 0 i)
    rwa [he]
  have hColScale (i : Qubit × B) (hi : ¬ IsUnit (U i)) (q : Qubit) :
      ∃ z : ℂ, z ≠ 0 ∧ u q i = z • u 0 i := by
    have hCases : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hCases with rfl | rfl
    · exact ⟨1, one_ne_zero, (one_smul ℂ _).symm⟩
    · obtain ⟨z,hz⟩ := hCollinear i hi
      exact ⟨z, fun he => hNeU 1 i (by rw [hz, he, zero_smul]), hz⟩
  obtain ⟨r₀,s₀,hr₀⟩ : ∃ r s, E a b r s ≠ 0 := by
    by_contra! he
    apply hE
    ext r s
    exact he r s
  let v (r : Qubit) := E a b r s₀
  let w (s : Qubit) := star (E a b r₀ s)
  have hv : v ≠ 0 := fun he => hr₀ (congrFun he r₀)
  have hw : w ≠ 0 := fun he => (star_ne_zero.mpr hr₀) (congrFun he s₀)
  have hNeighbor (j : Qubit × B) : ∃ i, H i j ≠ 0 := by
    induction hConn b j with
    | refl => exact ⟨a,hab⟩
    | @tail i j _ he _ => exact ⟨i,he.2⟩
  have hRev (i j : Qubit × B) (he : H i j ≠ 0) : H j i ≠ 0 := by
    have hij : i ≠ j := fun e => he (e ▸ hDiag j)
    exact (graphAdj_symm H hH ⟨hij,he⟩).2
  have hEntry (i j : Qubit × B) (r s : Qubit) :
      E i j r s = ∑ q : Qubit, u q j r * K q i j * star (u q i s) := by
    rw [hFactor, Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, Matrix.of_apply]
  have hNormalize (i j : Qubit × B) (hij : H i j ≠ 0) (r s : Qubit) :
      E a b r s = (H a b / H i j) * E i j r s := by
    rw [hRef i j hij, Matrix.smul_apply, smul_eq_mul, ← mul_assoc]
    field_simp
  have hCollapseLeft (j : Qubit × B) (hj : ¬ IsUnit (U j)) :
      ∃ z : ℂ, z ≠ 0 ∧ u 0 j = z • v := by
    obtain ⟨i,hij⟩ := hNeighbor j
    obtain ⟨z,hz⟩ := hCollinear j hj
    let x := H a b / H i j *
      (K 0 i j * star (u 0 i s₀) + z * K 1 i j * star (u 1 i s₀))
    apply qubit_ray_cancel (u 0 j) v x hv
    intro r
    have he : u 1 j r = z * u 0 j r := congrFun hz r
    change E a b r s₀ = _
    rw [hNormalize i j hij, hEntry, Fin.sum_univ_two, he]
    dsimp [x]
    ring
  have hCollapseRight (i : Qubit × B) (hi : ¬ IsUnit (U i)) :
      ∃ z : ℂ, z ≠ 0 ∧ u 0 i = z • w := by
    obtain ⟨j,hji⟩ := hNeighbor i
    have hij := hRev j i hji
    obtain ⟨z,hz⟩ := hCollinear i hi
    let x := star (H a b / H i j) *
      (star (u 0 j r₀ * K 0 i j) + star (u 1 j r₀ * K 1 i j * star z))
    apply qubit_ray_cancel (u 0 i) w x hw
    intro s
    have he : u 1 i s = z * u 0 i s := congrFun hz s
    change star (E a b r₀ s) = _
    rw [hNormalize i j hij, hEntry, Fin.sum_univ_two, he]
    simp only [x, star_mul', star_add, star_star]
    ring
  obtain ⟨x,hx,hxv⟩ := hCollapseLeft v₀ hCollapsed
  obtain ⟨y,hy,hyw⟩ := hCollapseRight v₀ hCollapsed
  have hwv : w = (y⁻¹ * x) • v := by
    have he := congrArg (fun a : Qubit → ℂ => y⁻¹ • a) (hyw.symm.trans hxv)
    simpa only [smul_smul, inv_mul_cancel₀ hy, one_smul] using he
  refine ⟨v,hv,?_,?_⟩
  · intro i hi q
    obtain ⟨z,hz,he⟩ := hColScale i hi q
    obtain ⟨d,hd,hv'⟩ := hCollapseLeft i hi
    exact ⟨z * d, mul_ne_zero hz hd, by rw [he,hv',smul_smul]⟩
  have hRefSingular : ¬ IsUnit (E a b) := by
    obtain ⟨i,hi⟩ := hNeighbor v₀
    intro hUnit
    have hEunit : IsUnit (E i v₀) := by
      rw [hRef i v₀ hi, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
      exact mul_ne_zero (pow_ne_zero _ (div_ne_zero hi hab))
        (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUnit))
    rw [hFactor] at hEunit
    exact hCollapsed (isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hEunit))
  intro i j hij hi hj
  have hSingular : ¬ IsUnit (Matrix.diagonal (fun q => K q i j)) := by
    intro hd
    have hi' : IsUnit (U i)ᴴ := by
      rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
      exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hi))
    have he : IsUnit (E i j) := by
      rw [hFactor]
      exact (hj.mul hd).mul hi'
    rw [hRef i j hij, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul,
      isUnit_iff_ne_zero] at he
    apply hRefSingular
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    intro hz
    exact he (by rw [hz, mul_zero])
  obtain ⟨q,hq⟩ : ∃ q : Qubit, K q i j ≠ 0 := by
    by_contra hZero
    have hz (q : Qubit) : K q i j = 0 := by
      by_contra hq
      exact hZero ⟨q,hq⟩
    have he := hNormalize i j hij r₀ s₀
    rw [hEntry i j r₀ s₀] at he
    simp only [hz, mul_zero, zero_mul, Finset.sum_const_zero] at he
    exact hr₀ he
  have hOther (t : Qubit) (ht : t ≠ q) : K t i j = 0 := by
    by_contra hn
    apply hSingular
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro k
    apply isUnit_iff_ne_zero.mpr
    fin_cases q <;> fin_cases t <;> fin_cases k <;> first
      | exact (ht rfl).elim
      | exact hq
      | exact hn
  have hRank (r s : Qubit) : E i j r s = u q j r * K q i j * star (u q i s) := by
    rw [hEntry, Finset.sum_eq_single q]
    · intro t _ ht
      rw [hOther t ht, mul_zero, zero_mul]
    · simp
  have hjv : ∃ z : ℂ, z ≠ 0 ∧ u q j = z • v := by
    apply qubit_ray_cancel (u q j) v
      (H a b / H i j * K q i j * star (u q i s₀)) hv
    intro r
    change E a b r s₀ = _
    rw [hNormalize i j hij, hRank]
    ring
  have hiw : ∃ z : ℂ, z ≠ 0 ∧ u q i = z • w := by
    apply qubit_ray_cancel (u q i) w
      (star (H a b / H i j * u q j r₀ * K q i j)) hw
    intro s
    change star (E a b r₀ s) = _
    rw [hNormalize i j hij, hRank]
    simp only [star_mul', star_star]
    ring
  obtain ⟨z,hz,he⟩ := hiw
  exact ⟨q, ⟨z * (y⁻¹ * x), mul_ne_zero hz (mul_ne_zero (inv_ne_zero hy) hx),
      by rw [he, hwv, smul_smul]⟩, hjv⟩


/-- Two collapsed coordinates in dimension four fill a whole output matter
ray. Any remaining coordinate then occupies its orthogonal ray. -/
private theorem passive_two_collapsed_force_no_spanning_of_card_four
    {M : Type*} [Fintype M] [DecidableEq M]
    (hCard : Fintype.card M = 4)
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (V : Qubit → CMatrix M M) (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → M → Qubit → ℂ)
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (i j : M) (hij : i ≠ j)
    (v : Qubit → ℂ) (hv : ∑ r, star (v r) * v r = 1)
    (hRay : ∀ q k, (k = i ∨ k = j) → ∃ z : ℂ, u q k = z • v)
    (k : M) (hki : k ≠ i) (hkj : k ≠ j) :
    ¬ IsUnit (Matrix.of (fun r q : Qubit => u q k r)) := by
  let coord (q : Qubit) := if q = 0 then i else j
  have hCoord : Function.Injective coord := by
    intro r s he
    have hCases (t : Qubit) : t = 0 ∨ t = 1 := by fin_cases t <;> simp
    rcases hCases r with rfl | rfl <;> rcases hCases s with rfl | rfl
    · rfl
    · exact (hij (by simpa [coord] using he)).elim
    · exact (hij (by simpa [coord] using he.symm)).elim
    · rfl
  let eqv : M ≃ Qubit × Qubit := Fintype.equivOfCardEq (by simp [hCard, Fintype.card_prod])
  let e (x : M) : Qubit × M := ((eqv x).1, coord (eqv x).2)
  have he : Function.Injective e := by
    intro x y heq
    apply eqv.injective
    exact Prod.ext (congrArg (fun p : Qubit × M => p.1) heq)
      (hCoord (congrArg (fun p : Qubit × M => p.2) heq))
  have hPart (x : M) : (e x).2 = i ∨ (e x).2 = j := by
    change coord (eqv x).2 = i ∨ coord (eqv x).2 = j
    unfold coord
    split <;> simp
  choose z hz using fun x : M => hRay (e x).1 (e x).2 (hPart x)
  let C : CMatrix M M := Matrix.of (fun m x => z x * V (e x).1 m (e x).2)
  have hCols (r : Qubit) (m x : M) : g (r,m) (e x) = v r * C m x := by
    have hu : u (e x).1 (e x).2 r = z x * v r := congrFun (hz x) r
    change gBlk g r (e x).1 m (e x).2 = _
    rw [hBlk, Matrix.mul_diagonal, hu]
    simp only [C, Matrix.of_apply]
    ring
  have hCl : Cᴴ * C = 1 := by
    ext x y
    have h := congrFun (congrFun hg (e x)) (e y)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, hCols,
      Matrix.one_apply, he.eq_iff] at h ⊢
    have hSum :
        (∑ r : Qubit, ∑ m : M, star (v r * C m x) * (v r * C m y)) =
          (∑ r : Qubit, star (v r) * v r) * ∑ m : M, star (C m x) * C m y := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [star_mul']
      ring
    rwa [hSum, hv, one_mul] at h
  have hCr : C * Cᴴ = 1 := mul_eq_one_comm.mp hCl
  have hOrth (q : Qubit) : (∑ r, star (v r) * u q k r) = 0 := by
    let f (m : M) := ∑ r : Qubit, star (v r) * g (r,m) (q,k)
    have hCf : Cᴴ *ᵥ f = 0 := by
      funext x
      have hNe : e x ≠ (q,k) := by
        intro h
        rcases hPart x with hP | hP
        · exact hki ((congrArg Prod.snd h).symm.trans hP)
        · exact hkj ((congrArg Prod.snd h).symm.trans hP)
      have h := congrFun (congrFun hg (e x)) (q,k)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        hCols, Matrix.one_apply_ne hNe] at h
      change (∑ m : M, star (C m x) * f m) = 0
      simp only [f, Finset.mul_sum]
      rw [Finset.sum_comm] at h
      refine (Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun r _ => ?_).trans h
      simp only [star_mul']
      ring
    have hF : f = 0 := by
      have h := congrArg C.mulVec hCf
      simpa only [Matrix.mulVec_mulVec, hCr, Matrix.one_mulVec, Matrix.mulVec_zero] using h
    have hMove (r : Qubit) (m : M) : g (r,m) (q,k) = V q m k * u q k r := by
      change gBlk g r q m k = _
      rw [hBlk, Matrix.mul_diagonal]
    obtain ⟨m,hm⟩ : ∃ m, V q m k ≠ 0 := by
      by_contra! h
      have he' := congrFun (congrFun (hV q) k) k
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, h] at he'
    have hz' : V q m k * (∑ r, star (v r) * u q k r) = f m := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      rw [hMove]
      ring
    rw [hF, Pi.zero_apply] at hz'
    exact (mul_eq_zero.mp hz').resolve_left hm
  intro hUk
  let U : CMatrix Qubit Qubit := Matrix.of (fun r q => u q k r)
  have hAdj : IsUnit Uᴴ := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
    exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hUk))
  have hKv : Uᴴ *ᵥ v = 0 := by
    funext q
    have h := congrArg star (hOrth q)
    simpa only [star_sum, star_mul', star_star, star_zero, Matrix.mulVec, dotProduct,
      Matrix.conjTranspose_apply, U, Matrix.of_apply, Pi.zero_apply, mul_comm] using h
  obtain ⟨S,hS⟩ := hAdj
  have hSm : (↑S⁻¹ : CMatrix Qubit Qubit) * Uᴴ = 1 := by rw [← hS]; exact S.inv_val
  have hv0 := congrArg (fun x => (↑S⁻¹ : CMatrix Qubit Qubit) *ᵥ x) hKv
  simp only [Matrix.mulVec_mulVec, hSm, Matrix.one_mulVec, Matrix.mulVec_zero] at hv0
  simp [hv0] at hv


private theorem passive_uniform_ray_disjoint_from_other_column
    {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (V : Qubit → CMatrix M M) (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → M → Qubit → ℂ)
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (q t : Qubit) (hqt : q ≠ t) (j : M) (v : Qubit → ℂ) (hv : v ≠ 0)
    (hRay : ∀ i, ∃ z : ℂ, z ≠ 0 ∧ u q i = z • v)
    (hOther : ∃ z : ℂ, z ≠ 0 ∧ u t j = z • v) : False := by
  let A := (V q)ᴴ * V t
  have hUnit : IsUnit A :=
    (IsUnit.of_mul_eq_one _ (hV q)).mul (IsUnit.of_mul_eq_one _ (mul_eq_one_comm.mp (hV t)))
  obtain ⟨z,hz,hzt⟩ := hOther
  have hSum : (∑ r, star (v r) * v r) ≠ 0 :=
    fun he => hv (dotProduct_star_self_eq_zero.mp he)
  have hZero (i : M) : A i j = 0 := by
    obtain ⟨w,hw,hwi⟩ := hRay i
    have hGram (r : Qubit) : ((gBlk g r q)ᴴ * gBlk g r t) i j =
        star (u q i r) * A i j * u t j r := by
      rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
      have hAssoc :
          (Matrix.diagonal (fun k => star (u q k r)) * (V q)ᴴ) *
              (V t * Matrix.diagonal (fun k => u t k r)) =
            (Matrix.diagonal (fun k => star (u q k r)) * A) *
                Matrix.diagonal (fun k => u t k r) := by simp only [A, Matrix.mul_assoc]
      change ((Matrix.diagonal (fun k => star (u q k r)) * (V q)ᴴ) *
          (V t * Matrix.diagonal (fun k => u t k r))) i j = _
      rw [hAssoc, Matrix.mul_diagonal, Matrix.diagonal_mul]
    have h := congrFun (congrFun (gBlk_col_gram_sum g hg q t) i) j
    simp only [hqt, if_false, Matrix.sum_apply, Matrix.zero_apply, hGram, hwi, hzt,
      Pi.smul_apply, smul_eq_mul, star_mul'] at h
    have hCalc (r : Qubit) : star w * star (v r) * A i j * (z * v r) =
        (A i j * (star w * z)) * (star (v r) * v r) := by ring
    simp only [hCalc] at h
    rw [← Finset.mul_sum] at h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp h).resolve_right hSum)).resolve_right
      (mul_ne_zero (star_ne_zero.mpr hw) hz)
  obtain ⟨U,hU⟩ := hUnit
  have hUleft : (↑U⁻¹ : CMatrix M M) * A = 1 := by rw [← hU]; exact U.inv_val
  have h := congrFun (congrFun hUleft j) j
  simp [Matrix.mul_apply, hZero] at h

private theorem qubit_proportional_columns_not_unit
    (u : Qubit → Qubit → ℂ) (v : Qubit → ℂ) (a b : ℂ)
    (ha : u 0 = a • v) (hb : u 1 = b • v) :
    ¬ IsUnit (Matrix.of fun r q : Qubit => u q r) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, Matrix.det_fin_two]
  simp only [Matrix.of_apply, ha, hb, Pi.smul_apply, smul_eq_mul]
  ring

omit [Nonempty B] in
private theorem weighted_c4_opposite_side_adj
    (H : CMatrix (Qubit × B) (Qubit × B))
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (i j : Fin 4) (hij : (i.val < 2) ≠ (j.val < 2)) :
    H (C.e i) (C.e j) ≠ 0 := by
  intro he
  have hCan : C.toCanon H = (C.α : ℂ) • weightedSignedC4H C.cs C.sn := C.hEq
  have h := congrFun (congrFun hCan i) j
  rw [C.toCanon_apply, he, mul_zero, zero_mul, Matrix.smul_apply, smul_eq_mul] at h
  have hNonzero : weightedSignedC4H C.cs C.sn i j ≠ 0 := by
    have hcs := Complex.ofReal_ne_zero.mpr C.hcs_ne
    have hsn := Complex.ofReal_ne_zero.mpr C.hsn_ne
    fin_cases i <;> fin_cases j <;> simp [weightedSignedC4H, hcs, hsn] at hij ⊢
  exact (mul_ne_zero (Complex.ofReal_ne_zero.mpr C.hα) hNonzero) h.symm

private theorem exists_opposite_side_except (i j : Fin 4) :
    ∃ k : Fin 4, k ≠ j ∧ (i.val < 2) ≠ (k.val < 2) := by
  by_cases hi : i.val < 2
  · by_cases hj : j = 2
    · exact ⟨3, hj ▸ (by decide : (3 : Fin 4) ≠ 2), by simp [hi]⟩
    · exact ⟨2, Ne.symm hj, by simp [hi]⟩
  · by_cases hj : j = 0
    · exact ⟨1, hj ▸ (by decide : (1 : Fin 4) ≠ 0), by simp [hi]⟩
    · exact ⟨0, Ne.symm hj, by simp [hi]⟩

private theorem ctx_nonzero_probe_forces_spanning_of_card_four_and_connected_deletion
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hCard : Fintype.card (Qubit × B) = 4)
    (hDelete : ∀ i j c, i ≠ c → j ≠ c →
      Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧ graphAdj H x y) i j)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hNorm : ∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1)
    (hBlk : ∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r))
    (rB sB : Qubit)
    (hProbe :
      let W := localLiftB h * localLiftA g
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0) :
    ∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r)) := by
  let M := Qubit × B
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r t => u t i r)
  intro c
  by_contra hc
  let W := localLiftB h * localLiftA g
  let E (i j : M) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
  let K (q : Qubit) := (V q)ᴴ *
    (∑ p : Qubit, (w (q,p) : ℂ) • ((gBlk h sB p)ᴴ * gBlk h rB p)) * V q
  have hW := ctx.hG_mul _ hh _ hg
  have hG := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hFactor (i j : M) :
      E i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ := by
    simp only [E, hω]
    exact passive_edge_probe_factorization w g h V u hBlk rB sB i j
  have hRef (i j : M) (hij : H i j ≠ 0) : E i j = (H i j / H a b) • E a b := by
    ext r s
    have he := ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j a b
      (fun e => hij (e ▸ hDiag j)) (fun e => hab (e ▸ hDiag b)) (r,rB) (s,sB)
    change H a b * E i j r s = H i j * E a b r s at he
    change E i j r s = (H i j / H a b) * E a b r s
    apply mul_left_cancel₀ hab
    rw [he, ← mul_assoc, mul_div_cancel₀ _ hab]
  obtain ⟨v,hv,hCollapse,hEdge⟩ :=
    passive_edge_probe_rays H hH hDiag hConn a b hab E u K hNorm hFactor hRef hProbe c hc
  obtain ⟨p,hp⟩ := ctx_passive_nonzero_probe_has_spanning_fibre
    ctx H hDiag hConn a b hab hKern w hω g h hg hh V u hNorm hBlk rB sB hProbe
  have hp' : p ≠ c := fun he => hc (he ▸ hp)
  have hFull (i : M) (hi : i ≠ c) : IsUnit (U i) := by
    by_contra h
    have hpi : p ≠ i := fun he => h (he ▸ hp)
    let v' := u 0 c
    obtain ⟨x,hx,hxv⟩ := hCollapse c hc 0
    have hv' : ∑ r, star (v' r) * v' r = 1 := by
      simp only [v', Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
        ← Complex.ofReal_sum, hNorm, Complex.ofReal_one]
    have hRay (q : Qubit) (j : M) (hj : j = c ∨ j = i) :
        ∃ z : ℂ, u q j = z • v' := by
      have hd : ¬ IsUnit (U j) := hj.elim (fun e => e.symm ▸ hc) (fun e => e.symm ▸ h)
      obtain ⟨y,_,hy⟩ := hCollapse j hd q
      refine ⟨y * x⁻¹, ?_⟩
      change u q j = (y * x⁻¹) • u 0 c
      rw [hy, hxv, smul_smul, mul_assoc, inv_mul_cancel₀ hx, mul_one]
    exact passive_two_collapsed_force_no_spanning_of_card_four hCard g hG V hV
      u hBlk c i hi.symm v' hv' hRay p hp' hpi hp

  have hNext (j : M) (hj : j ≠ p)
      (h : Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧ graphAdj H x y) p j) :
      ∃ k : M, k ≠ c ∧ H p k ≠ 0 := by
    induction h with
    | refl => exact (hj rfl).elim
    | @tail i k _ he ih =>
      by_cases hi : i = p
      · subst i
        exact ⟨k,he.2.1,he.2.2.2⟩
      · exact ih hi
  obtain ⟨j,hjc,hjp⟩ : ∃ j : M, j ≠ c ∧ j ≠ p := by
    by_contra! h
    have hEq : (Finset.univ : Finset M) = {c,p} := by
      ext i
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact em (i = c) |>.elim Or.inl (fun hi => Or.inr (h i hi))
    have hCnt := congrArg Finset.card hEq
    simp [hp'.symm] at hCnt
    have h4 : Fintype.card M = 4 := hCard
    omega
  obtain ⟨p',hpc,hpp⟩ := hNext j hjp (hDelete p j c hp' hjc)
  obtain ⟨q,hpq,_⟩ := hEdge p p' hpp hp (hFull p' hpc)
  let Matches (i : M) (t : Qubit) := ∃ z : ℂ, z ≠ 0 ∧ u t i = z • v
  have hUnique (i : M) (hi : i ≠ c) (s t : Qubit)
      (hs : Matches i s) (ht : Matches i t) : s = t := by
    by_contra hst
    obtain ⟨x,_,hx⟩ := hs
    obtain ⟨y,_,hy⟩ := ht
    fin_cases s <;> fin_cases t <;> first
    | exact hst rfl
    | exact qubit_proportional_columns_not_unit (fun q => u q i) v x y hx hy (hFull i hi)
    | exact qubit_proportional_columns_not_unit (fun q => u q i) v y x hy hx (hFull i hi)
  have hStep (i j : M) (hi : i ≠ c) (hj : j ≠ c)
      (hij : H i j ≠ 0) (hqi : Matches i q) : Matches j q := by
    obtain ⟨t,hqi',hqj⟩ := hEdge i j hij (hFull i hi) (hFull j hj)
    rw [hUnique i hi t q hqi' hqi] at hqj
    exact hqj

  have hAll (j : M) : Matches j q := by
    by_cases hj : j = c
    · exact hCollapse j (hj.symm ▸ hc) q
    induction hDelete p j c hp' hj with
    | refl => exact hpq
    | @tail i k _ he ih =>
      exact hStep i k he.1 he.2.1 he.2.2.2 (ih he.1)
  let t : Qubit := if q = 0 then 1 else 0
  have hqt : q ≠ t := by fin_cases q <;> simp [t]
  exact passive_uniform_ray_disjoint_from_other_column g hG V hV u hBlk q t hqt c v hv
    hAll (hCollapse c hc t)

omit [Nonempty B] in
private theorem weightedSignedC4_connected_deletion
    (H : CMatrix (Qubit × B) (Qubit × B))
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (p j c : Qubit × B) (hp : p ≠ c) (hj : j ≠ c) :
    Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧ graphAdj H x y) p j := by
  let M := Qubit × B
  let side (i : M) : Prop := (C.e.symm i).val < 2
  have hadj (i j : M) (hh : side i ≠ side j) : H i j ≠ 0 := by
    simpa only [C.e.apply_symm_apply] using
      weighted_c4_opposite_side_adj H C (C.e.symm i) (C.e.symm j) hh
  have hOpp (i : M) : ∃ j : M, j ≠ c ∧ side i ≠ side j := by
    obtain ⟨j,hj,hside⟩ := exists_opposite_side_except (C.e.symm i) (C.e.symm c)
    refine ⟨C.e j, ?_, ?_⟩
    · intro he
      apply hj
      simpa only [C.e.symm_apply_apply] using congrArg C.e.symm he
    · simpa only [side, C.e.symm_apply_apply] using hside

  have hStep (i j : M) (hi : i ≠ c) (hj : j ≠ c) (he : side i ≠ side j) :
      i ≠ c ∧ j ≠ c ∧ graphAdj H i j :=
    ⟨hi,hj,fun e => he (congrArg side e),hadj i j he⟩
  by_cases hSide : side p = side j
  · obtain ⟨k,hkc,hps⟩ := hOpp p
    exact .tail (.single (hStep p k hp hkc hps))
      (hStep k j hkc hj (fun he => hps (hSide.trans he.symm)))
  · exact .single (hStep p j hp hj hSide)

/-- On a weighted signed four-cycle, a nonzero two-site block forces
spanning at every passive fibre. The observable may be any output block. -/
theorem ctx_weightedSignedC4_nonzero_probe_forces_all_spanning
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hNorm : ∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1)
    (hBlk : ∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r))
    (rB sB : Qubit)
    (hProbe :
      let W := localLiftB h * localLiftA g
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0) :
    ∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r)) := by
  have hCard : Fintype.card (Qubit × B) = 4 := by
    simpa only [Fintype.card_fin] using Fintype.card_congr C.e.symm
  exact ctx_nonzero_probe_forces_spanning_of_card_four_and_connected_deletion ctx H hH hDiag
    hConn hCard (weightedSignedC4_connected_deletion H C) a b hab hKern w hω
    g h hg hh V hV u hNorm hBlk rB sB hProbe

/-- A singular Hermitian probe for each gate at a both-passive site gives an
arbitrary-depth PPT return on weighted signed (C_4). Spanning of the two
rays is a consequence of the probe on this graph. -/
theorem ctx_weightedSignedC4_ppt_of_passive_siteA_singular_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ Q : CMatrix Qubit Qubit, Q.IsHermitian ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        contractSiteB Q R ≠ 0 ∧ ¬ IsUnit (contractSiteB Q R))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply ctx_diagonal_ppt_of_passive_siteA_singular_probes_with_spanning_rays
    ctx H hH hDiag hConn a b hab hKern w hw hω ?_ word hMem ρM hρM
  intro g hg
  obtain ⟨h, hh, Q, hQ, hProbe⟩ := hProbes g hg
  let W := localLiftB h * localLiftA g
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
  change contractSiteB Q R ≠ 0 ∧ ¬ IsUnit (contractSiteB Q R) at hProbe
  obtain ⟨rB,sB,hBlock⟩ : ∃ r s : Qubit, R.submatrix (fun t => (t,r)) (fun t => (t,s)) ≠ 0 := by
    by_contra! hZero
    exact hProbe.1 (by simp [contractSiteB, hZero])
  obtain ⟨V, u, hV, hNorm, hBlk, _⟩ := HeadlineShadowGQuantumB2Ge3Closure.both_passive_columns_factorization g
    (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) (hPass g hg)
  have hSpan := ctx_weightedSignedC4_nonzero_probe_forces_all_spanning ctx H hH hDiag hConn C
    a b hab hKern w hω g h hg hh V (fun q => (hV q).1) u hNorm hBlk rB sB hBlock
  exact ⟨h, hh, V, u, Q, hQ, fun q => (hV q).1, hNorm, hBlk, hSpan, hProbe⟩

/-- Native threshold exclusion for the weighted signed four-cycle singular-probe return. -/
theorem ctx_weightedSignedC4_not_gie_of_passive_siteA_singular_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ Q : CMatrix Qubit Qubit, Q.IsHermitian ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        contractSiteB Q R ≠ 0 ∧ ¬ IsUnit (contractSiteB Q R))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_weightedSignedC4_ppt_of_passive_siteA_singular_probes ctx H hH hDiag hConn C a b hab
    hKern w hw hω hPass hProbes word hMem ρM.matrix ρM.positive


/-- The off-diagonal support of a connected diagonally shifted involution
stays connected when a vertex is deleted. If two neighbors of the deleted
vertex lack a direct edge, the off-diagonal square identity supplies an
alternative two-step path. -/
theorem shifted_involution_connected_after_vertex_deletion
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (hConn : IsConnectedGraph H)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (a b c : M) (ha : a ≠ c) (hb : b ≠ c) :
    Relation.ReflTransGen (fun i j => i ≠ c ∧ j ≠ c ∧ graphAdj H i j) a b := by
  let R (i j : M) := i ≠ c ∧ j ≠ c ∧ graphAdj H i j
  let G := Matrix.diagonal d + γ • H
  have hOff (i j : M) (hij : i ≠ j) : G i j ≠ 0 ↔ H i j ≠ 0 := by
    simp only [G, Matrix.add_apply, Matrix.diagonal_apply_ne _ hij, zero_add,
      Matrix.smul_apply, smul_eq_mul, mul_ne_zero_iff]
    exact ⟨And.right, fun h => ⟨hγ,h⟩⟩
  have hBridge (i j : M) (hi : graphAdj H c i) (hj : graphAdj H c j) :
      Relation.ReflTransGen R i j := by
    by_cases he : i = j
    · subst j
      exact .refl
    by_cases hEdge : H i j ≠ 0
    · exact .single ⟨hi.1.symm,hj.1.symm,he,hEdge⟩
    have hGij : G i j = 0 := by by_contra hn; exact hEdge ((hOff i j he).mp hn)
    obtain ⟨k,hkc,hProd⟩ : ∃ k, k ≠ c ∧ G i k * G k j ≠ 0 := by
      by_contra! hn
      have hE := congrFun (congrFun hSq i) j
      change (G * G) i j = (1 : CMatrix M M) i j at hE
      rw [Matrix.mul_apply, Matrix.one_apply_ne he, Finset.sum_eq_single c] at hE
      · have hGic := (hOff i c hi.1.symm).mpr (graphAdj_symm H hH hi).2
        have hGcj := (hOff c j hj.1).mpr hj.2
        exact (mul_ne_zero hGic hGcj) hE
      · exact fun k _ hkc => hn k hkc
      · simp
    have hik : i ≠ k := by
      intro e
      subst k
      exact hProd (by rw [hGij,mul_zero])
    have hkj : k ≠ j := by
      intro e
      subst k
      exact hProd (by rw [hGij,zero_mul])
    have h1 := (hOff i k hik).mp ((mul_ne_zero_iff.mp hProd).1)
    have h2 := (hOff k j hkj).mp ((mul_ne_zero_iff.mp hProd).2)
    exact .tail (.single ⟨hi.1.symm,hkc,hik,h1⟩) ⟨hkc,hj.1.symm,hkj,h2⟩
  have reach (j : M) (h : graphReach H a j) :
      (j ≠ c → Relation.ReflTransGen R a j) ∧
        (j = c → ∀ k, graphAdj H c k → Relation.ReflTransGen R a k) := by
    induction h with
    | refl => exact ⟨fun _ => .refl, fun h => (ha h).elim⟩
    | @tail i j _ hij ih =>
      constructor
      · intro hj
        by_cases hi : i = c
        · exact ih.2 hi j (hi ▸ hij)
        · exact .tail (ih.1 hi) ⟨hi,hj,hij⟩
      · intro hj k hk
        subst j
        exact (ih.1 hij.1).trans (hBridge i k (graphAdj_symm H hH hij) hk)
  exact (reach b (hConn a b)).1 hb


/-- A nonzero passive probe rules out all collapsed fibres for a
connected shifted involution on four mediator labels, including triangle
shadows. -/
theorem ctx_shifted_four_vertex_nonzero_probe_forces_all_spanning
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hCard : Fintype.card (Qubit × B) = 4)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hNorm : ∀ t i, ∑ r, ‖u t i r‖ ^ 2 = 1)
    (hBlk : ∀ t r, gBlk g r t = V t * Matrix.diagonal (fun i => u t i r))
    (rB sB : Qubit)
    (hProbe :
      let W := localLiftB h * localLiftA g
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0) :
    ∀ i, IsUnit (Matrix.of (fun r t : Qubit => u t i r)) := by
  exact ctx_nonzero_probe_forces_spanning_of_card_four_and_connected_deletion
    ctx H hH hDiag hConn hCard (shifted_involution_connected_after_vertex_deletion H hH hConn d γ hγ hSq)
    a b hab hKern w hω g h hg hh V hV u hNorm hBlk rB sB hProbe


open private insertMatterRay insertMatterRay_mul_apply insertMatterRay_kronecker
  insertMatterRay_sandwich localLiftB_mul_insertMatterRay rectangular_sandwich_assoc
  rectangular_sandwich_nested
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster
open private gBlk_mul_zw from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

/-- The mediator operator tested by an uncontracted site-B output entry. -/
def siteBProbeOperator {M : Type*} [Fintype M]
    (τ : CMatrix Qubit Qubit) (h : CMatrix (Qubit × M) (Qubit × M)) (r s : Qubit) :
    CMatrix M M :=
  ∑ p : Qubit, ∑ q : Qubit, τ p q • ((gBlk h s q)ᴴ * gBlk h r p)

private theorem localLiftA_insertMatterRay_entry {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (ψ : Qubit → ℂ)
    (r t s : Qubit) (i j : M) :
    (localLiftA g * insertMatterRay ψ : Matrix (Whole M) (Qubit × M) ℂ) ((r,t),i) (s,j) =
      if t = s then (∑ p : Qubit, ψ p • gBlk g r p) i j else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  simp only [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply, insertMatterRay, Matrix.of_apply]
  calc
    _ = ∑ p : Qubit, if t = s then gBlk g r p i j * ψ p else 0 := by
      refine Finset.sum_congr rfl fun p _ => ?_
      change (∑ q : Qubit, ∑ k : M,
          (if t = q then gBlk g r p i k else 0) *
            (ψ p * (1 : CMatrix (Qubit × M) (Qubit × M)) (q,k) (s,j))) = _
      rw [Finset.sum_eq_single s]
      · rw [Finset.sum_eq_single j]
        · simp only [Matrix.one_apply_eq, mul_one, ite_mul, zero_mul]
        · intro k _ hk
          simp [hk]
        · simp
      · intro q _ hq
        apply Finset.sum_eq_zero
        intro k _
        simp [hq]
      · simp
    _ = _ := by
      by_cases ht : t = s <;> simp [ht, Matrix.sum_apply, Matrix.smul_apply, mul_comm]

private theorem pure_slice_block_factorization
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hTr : τ.trace = 1)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) :
    ∃ (V : CMatrix (Qubit × B) (Qubit × B)) (u : (Qubit × B) → Qubit → ℂ),
      Vᴴ * V = 1 ∧ V * Vᴴ = 1 ∧
      (∀ i, ∑ r, ‖u i r‖ ^ 2 = 1) ∧
      ∀ r, (∑ p : Qubit, ψ p • gBlk g r p) = V * Matrix.diagonal (fun i => u i r) := by
  let M := Qubit × B
  let U : CMatrix Qubit Qubit := Matrix.of (fun r s => if s = 0 then ψ r else orthQubitVec ψ r)
  have hU : Uᴴ * U = 1 := by
    ext r s
    have hψ' := hψ
    simp only [Fin.sum_univ_two] at hψ'
    fin_cases r <;> fin_cases s <;>
      simp [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, orthQubitVec] <;>
      first | exact hψ' | simpa only [mul_comm, add_comm] using hψ' | ring
  let A : CMatrix (Qubit × M) (Qubit × M) := U ⊗ₖ (1 : CMatrix M M)
  have hA : Aᴴ * A = 1 := by
    rw [show A = U ⊗ₖ (1 : CMatrix M M) from rfl, Matrix.conjTranspose_kronecker,
      Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, hU, Matrix.one_mul,
      Matrix.one_kronecker_one]
  let g' := g * A
  have hG := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hG' : g'ᴴ * g' = 1 := by
    rw [show g' = g * A from rfl, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc gᴴ g, hG, Matrix.one_mul, hA]
  have hCol (p : Qubit) : gBlk A p 0 = ψ p • (1 : CMatrix M M) := by
    ext i j
    simp [A, U, gBlk, Matrix.kroneckerMap_apply]
  have hActual (r : Qubit) : gBlk g' r 0 = ∑ p : Qubit, ψ p • gBlk g r p := by
    rw [show g' = g * A from rfl, gBlk_mul_zw]
    simp only [hCol, Matrix.mul_smul, Matrix.mul_one, Fin.sum_univ_two]
  have hω' (a b c d : Qubit) : ctx.ω.matrix (a,b) (c,d) = ψ a * star (ψ c) * τ b d := by
    simp [hω, ketBra, Matrix.vecMulVec_apply, Matrix.kroneckerMap_apply]
  have hPass : IsPassiveColSlice g' 0 := by
    intro r s i j hij
    rw [hActual,hActual]
    exact ctx_pure_slice_connected_ge3_gram_diag ctx H hH hDiag hNe hKern c hCard ψ hψ τ hTr hω' g hg
      r s i j hij
  obtain ⟨V,u0,u1,hVl,hVr,h0,h1,hn⟩ :=
    HeadlineShadowGQuantumB2Ge3Master.passive_col0_exact_factorization g' hG' hPass
  let u (i : M) (r : Qubit) := if r = 0 then u0 i else u1 i
  refine ⟨V,u,hVl,hVr,fun i => ?_,fun r => ?_⟩
  · simpa [u, Fin.sum_univ_two] using hn i
  · have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
    rcases hr with rfl | rfl
    · simpa [u, hActual] using h0
    · simpa [u, hActual] using h1

omit [Nonempty B] in
private theorem pure_slice_edge_probe_factor
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (V : CMatrix (Qubit × B) (Qubit × B)) (u : (Qubit × B) → Qubit → ℂ)
    (hBlk : ∀ r, (∑ p : Qubit, ψ p • gBlk g r p) = V * Matrix.diagonal (fun i => u i r))
    (i j : Qubit × B) (rh sh : Qubit) :
    let W := localLiftB h * localLiftA g
    (partialTraceRight (W * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rh)) (fun s => (s,sh)) =
      (Vᴴ * siteBProbeOperator τ h rh sh * V) i j • ketBra (u j) (u i) := by
  intro W
  let M := Qubit × B
  let D : CMatrix (Qubit × M) (Qubit × M) := (1 : CMatrix Qubit Qubit) ⊗ₖ V
  let h' := h * D
  let U (i : M) : CMatrix Qubit Qubit := ketBra (u i) ψ
  let d : CMatrix (Qubit × M) (Qubit × M) :=
    Matrix.of fun p q => if p.2 = q.2 then U q.2 p.1 q.1 else 0
  have hD (r s : Qubit) : gBlk D r s = if r = s then V else 0 := by
    ext k l
    by_cases he : r = s <;> simp [D, gBlk, Matrix.kroneckerMap_apply, he]
  have hDB (r s : Qubit) : gBlk d r s = Matrix.diagonal (fun k => U k r s) := by
    ext k l
    by_cases he : k = l
    · subst l
      simp [d,gBlk]
    · simp [d,gBlk,he]
  have hDlift : localLiftA D = localLiftB D := by
    ext ⟨⟨a,b⟩,k⟩ ⟨⟨c,f⟩,l⟩
    change localLiftA D ((a,b),k) ((c,f),l) = localLiftB D ((a,b),k) ((c,f),l)
    rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply,
      HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
    by_cases ha : a = c <;> by_cases hb : b = f <;>
      simp [D, Matrix.kroneckerMap_apply, ha, hb]
  have hU (k : M) (r : Qubit) : (∑ p : Qubit, ψ p * U k r p) = u k r := by
    have hFact (p : Qubit) : ψ p * U k r p = u k r * (star (ψ p) * ψ p) := by
      simp only [U, ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
      ring
    simp only [hFact, ← Finset.mul_sum, hψ, mul_one]
  have hLift : localLiftA g * insertMatterRay ψ =
      localLiftA (D * d) * insertMatterRay ψ := by
    ext ⟨⟨r,t⟩,k⟩ ⟨s,l⟩
    rw [localLiftA_insertMatterRay_entry, localLiftA_insertMatterRay_entry, hBlk]
    have hCol (p : Qubit) : gBlk (D * d) r p = V * Matrix.diagonal (fun k => U k r p) := by
      rw [gBlk_mul_zw, hD, hD, hDB, hDB]
      have hr : r = 0 ∨ r = 1 := by fin_cases r <;> simp
      rcases hr with rfl | rfl <;> simp
    simp only [hCol, Matrix.mul_diagonal, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    have hAr (p : Qubit) : ψ p * (V k l * U l r p) = V k l * (ψ p * U l r p) := by ring
    simp only [hAr, ← Finset.mul_sum, hU]
  let W' := localLiftB h' * localLiftA d
  have hW : W * insertMatterRay ψ = W' * insertMatterRay ψ := by
    change (localLiftB h * localLiftA g) * insertMatterRay ψ =
      (localLiftB (h * D) * localLiftA d) * insertMatterRay ψ
    rw [Matrix.mul_assoc, hLift, ← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul,
      hDlift, ← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_mul]
    rw [Matrix.mul_assoc (localLiftB h) (localLiftB D) (localLiftA d)]
    exact (Matrix.mul_assoc (localLiftB h) (localLiftB D * localLiftA d)
      (insertMatterRay ψ)).symm
  have hSand :
      W * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ matUnit j i) * Wᴴ =
        W' * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ matUnit j i) * W'ᴴ := by
    rw [insertMatterRay_kronecker, rectangular_sandwich_assoc, rectangular_sandwich_assoc, hW]
  rw [hSand]
  have hCompose := output_matUnit_fibre_composition (ketBra ψ ψ ⊗ₖ τ) d h' U hDB i j rh sh
  rw [show W' = localLiftB h' * localLiftA d from rfl]
  dsimp only at hCompose
  rw [hCompose]
  have hK (r s : Qubit) : gBlk h' r s = gBlk h r s * V := by
    rw [show h' = h * D from rfl, gBlk_mul_zw, hD, hD]
    have he : s = 0 ∨ s = 1 := by fin_cases s <;> simp
    rcases he with rfl | rfl <;> simp
  let K := (Vᴴ * siteBProbeOperator τ h rh sh * V) i j
  have hSingle :
      (partialTraceRight (localLiftB h' * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ matUnit j i) *
        (localLiftB h')ᴴ)).submatrix (fun r => (r,rh)) (fun s => (s,sh)) =
      K • ketBra ψ ψ := by
    ext r s
    change partialTraceRight (localLiftB h' * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ matUnit j i) *
      (localLiftB h')ᴴ) (r,rh) (s,sh) = _
    rw [HeadlineShadowGQuantumB2FourVertexClose.partialTraceRight_localLiftB_entry]
    simp only [Matrix.kroneckerMap_apply, mul_smul, ← Finset.smul_sum, Matrix.smul_mul,
      Matrix.trace_smul, Matrix.smul_apply, smul_eq_mul, trace_mul_matUnit, K]
    simp only [hK, Matrix.conjTranspose_mul, siteBProbeOperator, Matrix.mul_assoc,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    ring
  rw [hSingle, Matrix.mul_smul, Matrix.smul_mul]
  congr 1
  have hMul (v w x y : Qubit → ℂ) :
      ketBra v w * ketBra x y = (∑ r, star (w r) * x r) • ketBra v y := by
    ext r s
    simp only [ketBra, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    ring
  have hAdj : (U i)ᴴ = ketBra ψ (u i) := by
    ext r s
    simp [U, ketBra, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  rw [hAdj]
  change ketBra (u j) ψ * ketBra ψ ψ * ketBra ψ (u i) = _
  rw [hMul, hψ, one_smul, hMul, hψ, one_smul]


private theorem conjugating_noncommuting_probes_has_offdiagonal
    {M : Type*} [Fintype M] [DecidableEq M]
    (V A D : CMatrix M M) (hV : Vᴴ * V = 1) (hV' : V * Vᴴ = 1)
    (hNC : ¬ Commute A D) :
    (∃ i j, i ≠ j ∧ (Vᴴ * A * V) i j ≠ 0) ∨
      ∃ i j, i ≠ j ∧ (Vᴴ * D * V) i j ≠ 0 := by
  by_contra! h
  have hDiag (L : CMatrix M M) (hz : ∀ i j, i ≠ j → L i j = 0) :
      L = Matrix.diagonal (fun i => L i i) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp
    · rw [hz i j he, Matrix.diagonal_apply_ne _ he]
  have hC : Commute (Vᴴ * A * V) (Vᴴ * D * V) := by
    rw [hDiag _ h.1,hDiag _ h.2]
    show _ * _ = _ * _
    simp only [Matrix.diagonal_mul_diagonal, mul_comm]
  have hCancel (X : CMatrix M M) : Vᴴ * (V * X) = X := by
    rw [← Matrix.mul_assoc, hV, one_mul]
  have hCancel' (X : CMatrix M M) : V * (Vᴴ * X) = X := by
    rw [← Matrix.mul_assoc, hV', one_mul]
  have hEq := congrArg (fun X => V * X * Vᴴ) hC.eq
  apply hNC
  simpa only [Matrix.mul_assoc,hCancel,hCancel',hV',mul_one] using hEq

private theorem qubit_insert_ray_word_return
    (ctx : QuantumContext B) (ψ : Qubit → ℂ)
    (hGate : ∀ g, localLiftA g ∈ ctx.G →
      ∃ (v : Qubit → ℂ) (D : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
        IsUnit D ∧ localLiftA g * insertMatterRay ψ = insertMatterRay v * D)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G) :
    ∃ (v : Qubit → ℂ) (R : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))),
      localCircuit word * insertMatterRay ψ = insertMatterRay v * R := by
  let M := Qubit × B
  let A := CMatrix (Qubit × M) (Qubit × M)
  have hWord : ∃ (f : A), localLiftA f ∈ ctx.G ∧
      ∃ (v : Qubit → ℂ) (D R : A), IsUnit D ∧
        localLiftA f * insertMatterRay ψ = insertMatterRay v * D ∧
        localCircuit word * insertMatterRay ψ = insertMatterRay v * R := by
    induction word using List.reverseRecOn with
    | nil =>
      refine ⟨1, by simpa only [localLiftA_one] using ctx.hG_one, ψ, 1, 1, isUnit_one, ?_, ?_⟩
      · rw [localLiftA_one, Matrix.one_mul, Matrix.mul_one]
      · change (1 : CMatrix (Whole M) (Whole M)) * insertMatterRay (M := M) ψ =
          insertMatterRay (M := M) ψ * (1 : A)
        rw [Matrix.one_mul, Matrix.mul_one]
    | append_singleton word l ih =>
      obtain ⟨f,hf,v,D,R,hUnit,hD,hR⟩ := ih fun k hk => hMem k (List.mem_append_left [l] hk)
      have hl := hMem l (List.mem_append_right word (List.mem_singleton_self l))
      have hAppend : localCircuit (word ++ [l]) = l.toMatrix * localCircuit word := by
        rw [localCircuit_append]
        simp [localCircuit]
      cases l with
      | siteB h =>
        refine ⟨f,hf,v,D,h * R,hUnit,hD,?_⟩
        rw [hAppend, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, LocalLetter.toMatrix,
          localLiftB_mul_insertMatterRay, Matrix.mul_assoc]
      | siteA g =>
        change localLiftA g ∈ ctx.G at hl
        have hgf : localLiftA (g * f) ∈ ctx.G := by
          rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
          exact ctx.hG_mul _ hl _ hf
        obtain ⟨v',D',hUnit',hD'⟩ := hGate (g * f) hgf
        obtain ⟨V,hV⟩ := hUnit
        let Dinv : A := ↑V⁻¹
        have hDinv : D * Dinv = 1 := by rw [← hV]; exact V.val_inv
        have hEq : localLiftA g * (insertMatterRay (M := M) v * D) =
            insertMatterRay (M := M) v' * D' := by
          rw [← hD, ← Matrix.mul_assoc, HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul, hD']
        have hUpdate : localLiftA g * insertMatterRay (M := M) v =
            insertMatterRay v' * (D' * Dinv) := by
          calc
            localLiftA g * insertMatterRay (M := M) v =
                (localLiftA g * (insertMatterRay (M := M) v * D)) * Dinv := by
              rw [Matrix.mul_assoc (localLiftA g) (insertMatterRay (M := M) v * D) Dinv,
                Matrix.mul_assoc (insertMatterRay (M := M) v) D Dinv, hDinv, Matrix.mul_one]
            _ = insertMatterRay (M := M) v' * (D' * Dinv) := by
              rw [hEq, Matrix.mul_assoc (insertMatterRay (M := M) v') D' Dinv]
        refine ⟨g * f,hgf,v',D',(D' * Dinv) * R,hUnit',hD',?_⟩
        rw [hAppend, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, LocalLetter.toMatrix, hUpdate,
          Matrix.mul_assoc]
  obtain ⟨_,_,v,_,R,_,_,hR⟩ := hWord
  exact ⟨v,R,hR⟩

/-- A pure site-A factor and two noncommuting site-B probe operators force
PPT after arbitrary interleavings. The pure slices are factored by their
native Gram laws. The mediator transports can be arbitrary unitaries. -/
theorem ctx_pure_product_ppt_of_noncommuting_siteB_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef) (hTr : τ.trace = 1)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (h₁ h₂ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh₁ : localLiftB h₁ ∈ ctx.G) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (r₁ s₁ r₂ s₂ : Qubit)
    (hNC : ¬ Commute (siteBProbeOperator τ h₁ r₁ s₁) (siteBProbeOperator τ h₂ r₂ s₂))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  apply isPSDProductSum_ppt
  let M := Qubit × B
  let A := CMatrix (Qubit × M) (Qubit × M)
  have hNe : H ≠ 0 := fun hz => hab (by rw [hz]; rfl)
  have hGate (g : A) (hg : localLiftA g ∈ ctx.G) :
      ∃ (v : Qubit → ℂ) (D : A),
        IsUnit D ∧ localLiftA g * insertMatterRay ψ = insertMatterRay v * D := by
    obtain ⟨V,u,hVl,hVr,hNorm,hBlk⟩ :=
      pure_slice_block_factorization ctx H hH hDiag hNe hKern c hCard ψ hψ τ hTr hω g hg
    obtain ⟨h,hh,rB,sB,i₀,j₀,hij₀,hK₀⟩ :
        ∃ (h : A), localLiftB h ∈ ctx.G ∧
          ∃ (r s : Qubit) (i j : M), i ≠ j ∧ (Vᴴ * siteBProbeOperator τ h r s * V) i j ≠ 0 := by
      rcases conjugating_noncommuting_probes_has_offdiagonal V _ _ hVl hVr hNC with
        ⟨i,j,hij,h⟩ | ⟨i,j,hij,h⟩
      · exact ⟨h₁,hh₁,r₁,s₁,i,j,hij,h⟩
      · exact ⟨h₂,hh₂,r₂,s₂,i,j,hij,h⟩
    let W := localLiftB h * localLiftA g
    let K := Vᴴ * siteBProbeOperator τ h rB sB * V
    let E (i j : M) : CMatrix Qubit Qubit :=
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))
    have hW := ctx.hG_mul _ hh _ hg
    have hEntry (i j : M) (r s : Qubit) : E i j r s = K i j * u j r * star (u i s) := by
      have hFac := congrFun (congrFun (pure_slice_edge_probe_factor ψ hψ τ g h V u hBlk i j rB sB) r) s
      simpa only [E, W, K, hω, Matrix.smul_apply, smul_eq_mul, ketBra, Matrix.vecMulVec_apply,
        Pi.star_apply, mul_assoc] using hFac
    have hVec (i : M) : ∃ r, u i r ≠ 0 := by
      by_contra! h
      simpa [h] using hNorm i
    obtain ⟨r,s,hNZ⟩ : ∃ r s, E i₀ j₀ r s ≠ 0 := by
      obtain ⟨r,hr⟩ := hVec j₀
      obtain ⟨s,hs⟩ := hVec i₀
      exact ⟨r,s,by rw [hEntry]; exact mul_ne_zero (mul_ne_zero hK₀ hr) (star_ne_zero.mpr hs)⟩
    have hRatio (i j k l : M) (hij : i ≠ j) (hkl : k ≠ l) (r s : Qubit) :
        H k l * E i j r s = H i j * E k l r s :=
      ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j k l hij hkl (r,rB) (s,sB)
    have hDiff (i j : M) (hij : H i j ≠ 0) : i ≠ j := fun e => hij (e ▸ hDiag j)
    have hNZref : E a b r s ≠ 0 := by
      intro hz
      have he := hRatio i₀ j₀ a b hij₀ (hDiff a b hab) r s
      rw [hz,mul_zero] at he
      exact mul_ne_zero hab hNZ he
    have hKne (i j : M) (hij : H i j ≠ 0) : K i j ≠ 0 := by
      intro hz
      have he := hRatio i j a b (hDiff i j hij) (hDiff a b hab) r s
      rw [hEntry i j r s,hz,zero_mul,zero_mul,mul_zero] at he
      exact mul_ne_zero hij hNZref he.symm
    have hStep (i j : M) (hij : graphAdj H i j) :
        ∃ z : ℂ, z ≠ 0 ∧ u j = z • u i := by
      have hji := graphAdj_symm H hH hij
      obtain ⟨s,hs⟩ := hVec i
      let x := H j i * K i j * star (u i s)
      let y := H i j * K j i * star (u j s)
      have hx : x ≠ 0 := mul_ne_zero (mul_ne_zero hji.2 (hKne i j hij.2)) (star_ne_zero.mpr hs)
      have hz : u j = (x⁻¹ * y) • u i := by
        funext r
        have he := hRatio i j j i hij.1 hji.1 r s
        rw [hEntry i j r s,hEntry j i r s] at he
        have hc : x * u j r = y * u i r := by
          calc
            x * u j r = H j i * (K i j * u j r * star (u i s)) := by dsimp only [x]; ring
            _ = H i j * (K j i * u i r * star (u j s)) := he
            _ = y * u i r := by dsimp only [y]; ring
        change u j r = (x⁻¹ * y) * u i r
        rw [mul_assoc, ← hc, ← mul_assoc, inv_mul_cancel₀ hx, one_mul]
      exact ⟨_,fun he => by
        rw [he, zero_smul] at hz
        obtain ⟨r,hr⟩ := hVec j
        exact hr (congrFun hz r),hz⟩
    have hRay (i : M) : ∃ z : ℂ, z ≠ 0 ∧ u i = z • u a := by
      induction hConn a i with
      | refl => exact ⟨1,one_ne_zero,(one_smul ℂ _).symm⟩
      | @tail j k _ he ih =>
        obtain ⟨x,hx,hj⟩ := ih
        obtain ⟨y,hy,hk⟩ := hStep j k he
        exact ⟨y * x,mul_ne_zero hy hx,by rw [hk,hj,smul_smul]⟩
    choose z hz hu using hRay
    let D : A := (1 : CMatrix Qubit Qubit) ⊗ₖ (V * Matrix.diagonal z)
    have hVD : IsUnit (V * Matrix.diagonal z : CMatrix M M) :=
      (IsUnit.of_mul_eq_one _ hVr).mul (Matrix.isUnit_diagonal.mpr (Pi.isUnit_iff.mpr
        fun i => isUnit_iff_ne_zero.mpr (hz i)))
    obtain ⟨S,hS⟩ := hVD
    have hD : IsUnit D := by
      apply IsUnit.of_mul_eq_one ((1 : CMatrix Qubit Qubit) ⊗ₖ (↑S⁻¹ : CMatrix M M))
      change ((1 : CMatrix Qubit Qubit) ⊗ₖ (V * Matrix.diagonal z)) *
        ((1 : CMatrix Qubit Qubit) ⊗ₖ (↑S⁻¹ : CMatrix M M)) = 1
      have hInv : (V * Matrix.diagonal z : CMatrix M M) * (↑S⁻¹ : CMatrix M M) = 1 := by
        rw [← hS]
        exact S.val_inv
      rw [← Matrix.mul_kronecker_mul, hInv, Matrix.mul_one, Matrix.one_kronecker_one]
    refine ⟨u a,D,hD,?_⟩
    ext ⟨⟨r,t⟩,i⟩ ⟨s,j⟩
    rw [localLiftA_insertMatterRay_entry, insertMatterRay_mul_apply, hBlk, Matrix.mul_diagonal]
    have hEntry' : u j r = z j * u a r := congrFun (hu j) r
    by_cases he : t = s
    · simp [D, Matrix.kroneckerMap_apply, he, hEntry', Matrix.mul_diagonal]
      ring
    · simp [D, Matrix.kroneckerMap_apply, he]
  obtain ⟨v,R,hR⟩ := qubit_insert_ray_word_return ctx ψ hGate word hMem
  let Y := R * (τ ⊗ₖ ρM) * Rᴴ
  have hOut : localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ =
      (insertMatterRay v * Y : Matrix (Whole M) (Qubit × M) ℂ) * (insertMatterRay (M := M) v)ᴴ := by
    rw [hω, insertMatterRay_kronecker, rectangular_sandwich_assoc, hR]
    exact rectangular_sandwich_nested (insertMatterRay (M := M) v) (τ ⊗ₖ ρM) R
  rw [hOut]
  have hReturn :
      partialTraceRight ((insertMatterRay v * Y : Matrix (Whole M) (Qubit × M) ℂ) *
        (insertMatterRay (M := M) v)ᴴ) = ketBra v v ⊗ₖ partialTraceRight Y := by
    ext ⟨r,s⟩ ⟨u,t⟩
    simp only [partialTraceRight, insertMatterRay_sandwich, ketBra, Matrix.kroneckerMap_apply,
      Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
    rfl
  rw [hReturn]
  apply isPSDProductSum_single
  · exact Matrix.posSemidef_vecMulVec_self_star v
  · exact partialTraceRight_positive _ ((hτ.kronecker hρM).mul_mul_conjTranspose_same R)


private theorem matrix_adj_isUnit_of_isUnit
    {M : Type*} [Fintype M] [DecidableEq M] {A : CMatrix M M} (hA : IsUnit A) :
    IsUnit Aᴴ := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
  exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hA))

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem singular_raw_probe_column_on_triangle
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hConn : IsConnectedGraph H)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (E : (Qubit × B) → (Qubit × B) → CMatrix Qubit Qubit)
    (U : (Qubit × B) → CMatrix Qubit Qubit)
    (K : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hU : ∀ i, IsUnit (U i))
    (hFactor : ∀ i j, E i j = U j * Matrix.diagonal (fun t => K t i j) * (U i)ᴴ)
    (hRef : ∀ i j, H i j ≠ 0 → E i j = (H i j / H a b) • E a b)
    (hProbe : E a b ≠ 0 ∧ ¬ IsUnit (E a b)) :
    ∃ q, K q a b ≠ 0 ∧ ∀ t, t ≠ q → ∀ i j, H i j ≠ 0 → K t i j = 0 := by
  let X (i j : Qubit × B) : CMatrix Qubit Qubit := Matrix.diagonal (fun q => K q i j)
  change ∀ i j, E i j = U j * X i j * (U i)ᴴ at hFactor
  have hUadj (i : Qubit × B) := matrix_adj_isUnit_of_isUnit (hU i)
  have hRatio (i j k l : Qubit × B) (hij : H i j ≠ 0) (hkl : H k l ≠ 0) :
      H k l • E i j = H i j • E k l := by
    rw [hRef i j hij, hRef k l hkl, smul_smul, smul_smul]
    congr 1
    ring
  have hTarget (q : Qubit) (i k j : Qubit × B) (hij : H i j ≠ 0)
      (hkj : H k j ≠ 0) : K q i j = 0 ↔ K q k j = 0 := by
    have he := hRatio i j k j hij hkj
    rw [hFactor, hFactor] at he
    simp only [Matrix.mul_assoc, ← Matrix.mul_smul] at he
    have he' := (hU j).mul_left_cancel he
    have hRow (C : CMatrix Qubit Qubit) (z : ℂ) (hz : z ≠ 0)
        (t : Qubit × B) (hC : IsUnit C) :
        (∀ s, (z • (X t j * C)) q s = 0) ↔ K q t j = 0 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hz, false_or] using
        diagonal_mul_unit_eq_zero_iff (fun v => K v t j) C hC q
    rw [← hRow (U i)ᴴ (H k j) hkj i (hUadj i), ← hRow (U k)ᴴ (H i j) hij k (hUadj k)]
    apply Iff.of_eq
    simpa only [Matrix.mul_smul] using
      congrArg (fun A : CMatrix Qubit Qubit => ∀ s, A q s = 0) he'
  have hSource (q : Qubit) (i j k : Qubit × B) (hij : H i j ≠ 0)
      (hik : H i k ≠ 0) : K q i j = 0 ↔ K q i k = 0 := by
    have he := hRatio i j i k hij hik
    rw [hFactor i j, hFactor i k] at he
    simp only [← Matrix.smul_mul] at he
    have he' := (hUadj i).mul_right_cancel he
    have he'' := congrArg Matrix.conjTranspose he'
    simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, X,
      Matrix.diagonal_conjTranspose, Matrix.mul_smul] at he''
    have hRow (C : CMatrix Qubit Qubit) (z : ℂ) (hz : z ≠ 0)
        (t : Qubit × B) (hC : IsUnit C) :
        (∀ s, (z • (Matrix.diagonal (fun v => star (K v i t)) * C)) q s = 0) ↔ K q i t = 0 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hz, false_or, star_eq_zero] using
        diagonal_mul_unit_eq_zero_iff (fun v => star (K v i t)) C hC q
    rw [← hRow (U j)ᴴ (star (H i k)) (star_ne_zero.mpr hik) j (hUadj j),
        ← hRow (U k)ᴴ (star (H i j)) (star_ne_zero.mpr hij) k (hUadj k)]
    exact Iff.of_eq (congrArg (fun A : CMatrix Qubit Qubit => ∀ s, A q s = 0) he'')
  obtain ⟨q,hq⟩ : ∃ q, K q a b ≠ 0 := by
    by_contra! he
    apply hProbe.1
    rw [hFactor]
    simp [X,he]
  let S (j : Qubit × B) : Prop := ∃ i, H i j ≠ 0 ∧ K q i j ≠ 0
  have hS (i j : Qubit × B) (hij : H i j ≠ 0) : S j ↔ K q i j ≠ 0 := by
    constructor
    · rintro ⟨k,hkj,hK⟩
      exact (hTarget q k i j hkj hij).not.mp hK
    · exact fun h => ⟨i,hij,h⟩
  have hConst := constant_column_of_distance_two H hH hConn a b c hab hbc hca S
    (fun i j k hij hik => propext ((hS i j hij).trans
      ((hSource q i j k hij hik).not.trans (hS i k hik).symm)))
  refine ⟨q,hq,?_⟩
  intro t ht i j hij
  have hK : K q i j ≠ 0 := (hS i j hij).mp ((hConst b j).mp ⟨a,hab,hq⟩)
  by_contra hn
  have hX : IsUnit (X i j) := by
    apply Matrix.isUnit_diagonal.mpr
    apply Pi.isUnit_iff.mpr
    intro k
    apply isUnit_iff_ne_zero.mpr
    fin_cases q <;> fin_cases t <;> fin_cases k <;> first
      | exact (ht rfl).elim
      | exact hK
      | exact hn
  have hE : IsUnit (E i j) := by
    rw [hFactor]
    exact ((hU j).mul hX).mul (hUadj i)
  rw [hRef i j hij, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero] at hE
  apply hProbe.2
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hz
  exact hE (by rw [hz, mul_zero])

/-- On a connected shifted triangle shadow on four mediator labels, a
nonzero two-site block probe for each gate of a both-passive site suffices
for arbitrary-depth PPT. The blocks may be singular, non-Hermitian, or
invertible. The singular case derives isolation on the whole graph. -/
theorem ctx_shifted_four_vertex_ppt_of_passive_siteA_nonzero_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hCard : Fintype.card (Qubit × B) = 4)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ rB sB : Qubit,
        let W := localLiftB h * localLiftA g
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
          (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) * (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  have hGram (g : CMatrix (Qubit × M) (Qubit × M)) (hg : localLiftA g ∈ ctx.G) :
      ∀ q r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
    obtain ⟨h,hh,rB,sB,hProbe⟩ := hProbes g hg
    let W := localLiftB h * localLiftA g
    let E (i j : M) : CMatrix Qubit Qubit :=
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))
    by_cases hUnit : IsUnit (E a b)
    · exact ctx_passive_column_grams_scalar_of_invertible_twoSite_probe ctx H hH hDiag hConn
        a b c hab hbc hca hKern w hω g h hg hh (hPass g hg) rB sB hUnit
    have hG := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    obtain ⟨V,u,hV,hNorm,hBlk,_⟩ := HeadlineShadowGQuantumB2Ge3Closure.both_passive_columns_factorization
      g hG (hPass g hg)
    let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
    let K (q : Qubit) := (V q)ᴴ *
      (∑ p : Qubit, (w (q,p) : ℂ) • ((gBlk h sB p)ᴴ * gBlk h rB p)) * V q
    have hSpan : ∀ i, IsUnit (U i) :=
      ctx_shifted_four_vertex_nonzero_probe_forces_all_spanning ctx H hH hDiag hConn hCard
        d γ hγ hSq a b hab hKern w hω g h hg hh V (fun q => (hV q).1) u hNorm hBlk rB sB hProbe
    have hFactor (i j : M) : E i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ := by
      simp only [E, hω]
      exact passive_edge_probe_factorization w g h V u hBlk rB sB i j
    have hW := ctx.hG_mul _ hh _ hg
    have hRef (i j : M) (hij : H i j ≠ 0) : E i j = (H i j / H a b) • E a b := by
      ext r s
      have he := ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j a b
        (fun e => hij (e ▸ hDiag j)) (fun e => hab (e ▸ hDiag b)) (r,rB) (s,sB)
      change H a b * E i j r s = H i j * E a b r s at he
      change E i j r s = (H i j / H a b) * E a b r s
      apply mul_left_cancel₀ hab
      rw [he, ← mul_assoc, mul_div_cancel₀ _ hab]
    obtain ⟨q,hq,hIsolate⟩ :=
      singular_raw_probe_column_on_triangle H hH hConn a b c hab hbc hca E U K hSpan hFactor
        hRef ⟨hProbe,hUnit⟩
    have hScalar := ctx_passive_column_grams_scalar_of_isolated_twoSite_probe ctx H hH hDiag hConn
      a b hab hKern w hω g h hg hh V u (fun q => (hV q).1) hNorm hBlk q rB sB ⟨hq,hIsolate⟩
    exact passive_grams_of_one_scalar_column g (mul_eq_one_comm.mp hG) V u
      (fun q => (hV q).1) hBlk q hScalar
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρM hρM
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨x,hx⟩ := hGram g hg 0 0 0
  obtain ⟨y,hy⟩ := hGram g hg 0 0 1
  obtain ⟨z,hz⟩ := hGram gᴴ hAdj 0 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact ⟨x,y,z,hx,hy,hz⟩

/-- Native GIE exclusion from the corresponding PPT return. -/
theorem ctx_pure_product_not_gie_of_noncommuting_siteB_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef) (hTr : τ.trace = 1)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (h₁ h₂ : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hh₁ : localLiftB h₁ ∈ ctx.G) (hh₂ : localLiftB h₂ ∈ ctx.G)
    (r₁ s₁ r₂ s₂ : Qubit)
    (hNC : ¬ Commute (siteBProbeOperator τ h₁ r₁ s₁) (siteBProbeOperator τ h₂ r₂ s₂))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_pure_product_ppt_of_noncommuting_siteB_probes ctx H hH hDiag hConn a b hab hKern c hCard
    ψ hψ τ hτ hTr hω h₁ h₂ hh₁ hh₂ r₁ s₁ r₂ s₂ hNC
    word hMem ρM.matrix ρM.positive

/-- Native GIE exclusion from the corresponding PPT return. -/
theorem ctx_shifted_four_vertex_not_gie_of_passive_siteA_nonzero_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hCard : Fintype.card (Qubit × B) = 4)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (a b c : Qubit × B) (hab : H a b ≠ 0) (hbc : H b c ≠ 0) (hca : H c a ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ rB sB : Qubit,
        let W := localLiftB h * localLiftA g
        (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)).submatrix
          (fun r => (r,rB)) (fun s => (s,sB)) ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_shifted_four_vertex_ppt_of_passive_siteA_nonzero_probes ctx H hH hDiag hConn hCard d γ hγ hSq a b c hab hbc hca hKern w hw hω hPass hProbes
    word hMem ρM.matrix ρM.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll
