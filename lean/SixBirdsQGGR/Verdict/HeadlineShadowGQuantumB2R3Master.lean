import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

/-! # Rank-three mixed splitting

The adjoint sees rows of the forward circuit. Each saturated Type 1 or
paired tile has at most one other row label with shared input support.
The four-label table has orthogonal path-row projectors even when four
row labels share the same input support.

An exact control locates the limit of comparing a mixed product and its
adjoint in isolation. For the source (I + (X ⊗ X - Y ⊗ Y)/10)/4, take B
signed exchanges on label pairs (0,1) and (2,3). Precede them with an A
phase (-1)^(a*(u % 2)) and follow them with an A flip on labels 2 and 3
to obtain W. Let g be the A signed exchanges on (0,2) and (3,1).
The product gW and its adjoint pinch, and the first column has four
targets with two different A rays. The reverse product Wg has linearly
independent nonzero responses on input pairs (0,2) and (1,3). Strict
group membership excludes this control through the reverse product.

A different rotated paired-A control, embedded in eight mediator labels,
has zero off-diagonal matter responses for W, gW, Wg and gᴴWg, in both
orientations. The adjoint population entry at the two outputs of one
split is 6/25. Strict B2 constrains these population comparisons as well
as the matter comparisons. The matching argument below uses that extra
constraint to force a computational A frame at an exterior split.

-/

noncomputable section
set_option autoImplicit false

open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master

open HeadlineShadowGQFTExclusion HeadlineShadowGDecision HeadlineShadowGQuantumContext
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R3 HeadlineShadowGQuantumB2R3Repair
open HeadlineShadowGQuantumB2R3Full HeadlineShadowGQuantumB2R3Close HeadlineShadowGQuantumB2R3Finish
open HeadlineShadowGQuantumB2R3Uncond
open ConcreteSemantics Mediation Process
open FixedMediatorWords hiding Qubit

private theorem adjoint_readout {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (u v : M) :
    partialTraceRight (Wᴴ * (ω ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴᴴ) =
      ∑ t : M, (columnBlock W u t)ᴴ * ω * columnBlock W v t := by
  ext p q
  simp only [partialTraceRight, columnBlock, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.of_apply, star_star]
  refine Finset.sum_congr rfl fun t _ => ?_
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

private def RowsDisjoint {M : Type*} (W : CMatrix (Whole M) (Whole M)) (m n : M) : Prop :=
  ∀ t, columnBlock W m t = 0 ∨ columnBlock W n t = 0

private def RowCrossSeparated {M : Type*} (W : CMatrix (Whole M) (Whole M)) (m n : M) : Prop :=
  RowsDisjoint W m n ∨ ∃ P : CMatrix Path Path, P.IsHermitian ∧
    (∀ t, P * (columnBlock W m t)ᴴ = (columnBlock W m t)ᴴ) ∧
    (∀ t, columnBlock W n t * P = 0)

private def RowProfile {M : Type*} (W : CMatrix (Whole M) (Whole M)) (m : M) : Prop :=
  ∃ n, ∀ k, k ≠ m → k ≠ n → RowCrossSeparated W m k

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

private theorem adjoint_offdiag_of_row_profiles (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (hProfile : ∀ m, RowProfile W m) :
    ∀ u v : Qubit × B, u ≠ v →
      partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * W) = 0 := by
  have hZero := r3_C_zero_of_deg_le1 ctx H hH hDiag hNe hKern c₀ hGe3 Wᴴ (ctx.hG_adj _ hW)
  have hDeg : ∀ C : CMatrix Path Path, C.IsHermitian → C ≠ 0 →
      (∀ u v : Qubit × B, u ≠ v →
        partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Wᴴᴴ) = H v u • C) →
      ∀ u, ∃ y, ∀ v, v ≠ u → v ≠ y → H v u = 0 := by
    intro C _ hC hOff u
    obtain ⟨y,hy⟩ := hProfile u
    refine ⟨y, fun v hv hvy => ?_⟩
    have hCross : partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Wᴴᴴ) = 0 := by
      rcases hy v hv hvy with hd | ⟨P,hP,hL,hR⟩
      · rw [adjoint_readout]
        apply Finset.sum_eq_zero
        intro t _
        rcases hd t with ht | ht <;> simp [ht]
      · apply r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern Wᴴ
          (ctx.hG_adj _ hW) u v hv.symm P hP
        · rw [adjoint_readout, Matrix.mul_sum]
          simp only [← Matrix.mul_assoc, hL]
        · rw [adjoint_readout, Matrix.sum_mul]
          apply Finset.sum_eq_zero
          intro t _
          rw [Matrix.mul_assoc, hR, Matrix.mul_zero]
    rw [hOff u v hv.symm] at hCross
    exact (smul_eq_zero.mp hCross).resolve_right hC
  simpa only [Matrix.conjTranspose_conjTranspose] using (hZero hDeg).1

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem columnBlock_eq_zero_of_entries
    {W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))} {m t : Qubit × B}
    (h : ∀ p q, W (p,m) (q,t) = 0) : columnBlock W m t = 0 := Matrix.ext h

omit [Nonempty B] in
private theorem row_profile_type1
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWr : W * Wᴴ = 1)
    (u m : Qubit × B) (U : CMatrix Path Path) (hU : U * Uᴴ = 1)
    (hCol : ∀ i j k, W (i,k) (j,u) = if k = m then U i j else 0) :
    RowProfile W m := by
  refine ⟨m, fun k hk _ => Or.inl (fun t => ?_)⟩
  by_cases ht : t = u
  · subst t
    exact Or.inr (columnBlock_eq_zero_of_entries fun p q => by simp [hCol, hk])
  · exact Or.inl (columnBlock_eq_zero_of_entries fun p q =>
      r3_3B3_T1_row_sat W hWr u m U hU hCol p q t ht)

private theorem pair_leg_coisometries (L₀ L₁ : Matrix Qubit Path ℂ)
    (hc : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1) :
    L₀ * L₀ᴴ = 1 ∧ L₁ * L₁ᴴ = 1 ∧ L₀ * L₁ᴴ = 0 ∧
      (Matrix.of fun (p r : Path) => if p.1 = 0 then L₀ p.2 r else L₁ p.2 r)ᴴ *
        (Matrix.of fun (p r : Path) => if p.1 = 0 then L₀ p.2 r else L₁ p.2 r) = 1 := by
  let L : CMatrix Path Path := fun p q => if p.1 = 0 then L₀ p.2 q else L₁ p.2 q
  have hL : Lᴴ * L = 1 := by
    ext p q
    have he := congrFun (congrFun hc p) q
    simpa [L, Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), Fin.sum_univ_two] using he
  have hR := mul_eq_one_comm.mp hL
  refine ⟨?_,?_,?_,hL⟩ <;> ext b c
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (0,b)) (0,c)
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (1,b)) (1,c)
  · simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using
      congrFun (congrFun hR (0,b)) (1,c)

private theorem row_profile_pairA (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u m : Qubit × B)
    (hA : Is3B3PairFixedA ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) :
    RowProfile (localCircuit w) m := by
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA
  have hReach : m = m₀ ∨ m = m₁ := by
    by_contra! hz
    obtain ⟨a,b,p,h⟩ := hTouch
    exact h (by simp [hu,hz.1,hz.2])
  obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have pair_row (j n : Qubit × B) (L : Matrix Qubit Path ℂ)
      (hL : L * Lᴴ = 1) (s : ℂ) (hs : s * star s = 1)
      (hUj : ∀ a b p, localCircuit w ((a,b),j) (p,u) = U a 0 * L b p)
      (hVj : ∀ a b p, localCircuit w ((a,b),j) (p,v) = s * (U a 1 * (J * L) b p))
      (hn : ∀ k, k ≠ j → k ≠ n → ∀ a b p,
        localCircuit w ((a,b),k) (p,u) = 0 ∧ localCircuit w ((a,b),k) (p,v) = 0) :
      RowProfile (localCircuit w) j := by
    refine ⟨n, fun k hk hkn => Or.inl (fun t => ?_)⟩
    by_cases htu : t = u
    · subst t
      exact Or.inr (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => (hn k hk hkn a b p).1)
    · by_cases htv : t = v
      · subst t
        exact Or.inr (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => (hn k hk hkn a b p).2)
      · exact Or.inl (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p =>
          r3_3B3_T2A_row_sat _ hWr u v j hvu U J (mul_eq_one_comm.mp hU)
            (mul_eq_one_comm.mp hJ) L hL s hs hUj hVj a b p t htu htv)
  rcases hReach with h | h
  · subst m
    exact pair_row m₀ m₁ L₀ hL₀ 1 (by simp)
      (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
      (fun k hk hkn a b p => by simp [hu,hv,hk,hkn])
  · subst m
    exact pair_row m₁ m₀ L₁ hL₁ (-1) (by simp)
      (fun a b p => by simp [hu,hm.symm]) (fun a b p => by simp [hv,hm.symm])
      (fun k hk hkn a b p => by simp [hu,hv,hk,hkn])

omit [Nonempty B] in
private theorem t4_saturated_rows
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWr : W * Wᴴ = 1)
    (m Q : Path → Qubit × B) (hQ : Function.Injective Q)
    (U : CMatrix Qubit Qubit) (F : Qubit → CMatrix Qubit Qubit)
    (hU : U * Uᴴ = 1) (hF : ∀ a, F a * (F a)ᴴ = 1)
    (Ψ : CMatrix Path Path) (hΨ : Ψ * Ψᴴ = 1)
    (φ : Path → Path → ℂ) (hφ : ∀ q p, φ q p * star (φ q p) = 1)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      W ((a,b),m p) (r,Q q) = U a q.1 * F q.1 b q.2 * φ q p * Ψ p r)
    (p : Path) (t : Qubit × B) (ht : ∀ q, t ≠ Q q) :
    columnBlock W (m p) t = 0 := by
  apply columnBlock_eq_zero_of_entries
  rintro ⟨a,b⟩ r
  let wgt (t : Qubit × B) := ∑ x : Path, Complex.normSq (W ((a,b),m p) (x,t))
  have to_real (s : Qubit × B) :
      (∑ x : Path, W ((a,b),m p) (x,s) * star (W ((a,b),m p) (x,s))).re = wgt s := by
    simp [wgt, Complex.re_sum, Complex.mul_conj]
  have hTotal : ∑ t, wgt t = 1 := by
    have hh := congrFun (congrFun hWr ((a,b),m p)) ((a,b),m p)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hh
    rw [Fintype.sum_prod_type, Finset.sum_comm] at hh
    simpa only [Complex.re_sum, to_real, Complex.one_re] using congrArg Complex.re hh
  have hPath : ∑ x, Ψ p x * star (Ψ p x) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hΨ p) p
  have hSum (q : Path) :
      (∑ x : Path, W ((a,b),m p) (x,Q q) * star (W ((a,b),m p) (x,Q q))) =
        (U a q.1 * star (U a q.1)) * (F q.1 b q.2 * star (F q.1 b q.2)) := by
    have term (x : Path) :
        W ((a,b),m p) (x,Q q) * star (W ((a,b),m p) (x,Q q)) =
          ((U a q.1 * star (U a q.1)) * (F q.1 b q.2 * star (F q.1 b q.2))) *
            (φ q p * star (φ q p)) * (Ψ p x * star (Ψ p x)) := by
      rw [hIn]
      simp only [star_mul']
      ring
    simp_rw [term, hφ, mul_one, ← Finset.mul_sum, hPath, mul_one]
  have hSumQ :
      (∑ q : Path, ∑ x : Path, W ((a,b),m p) (x,Q q) * star (W ((a,b),m p) (x,Q q))) = 1 := by
    simp only [hSum, Fintype.sum_prod_type (α₁ := Qubit), ← Finset.mul_sum]
    have hF' (c : Qubit) : ∑ j, F c b j * star (F c b j) = 1 := by
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun (hF c) b) b
    simp only [hF', mul_one]
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun (congrFun hU a) a
  let I : Finset (Qubit × B) := Finset.univ.image Q
  have hImg : ∑ t ∈ I, wgt t = 1 := by
    rw [Finset.sum_image (fun _ _ _ _ h => hQ h)]
    simpa only [Complex.re_sum, to_real, Complex.one_re] using congrArg Complex.re hSumQ
  have hRest : ∑ t ∈ Finset.univ \ I, wgt t = 0 := by
    have h := Finset.sum_sdiff (Finset.subset_univ I) (f := wgt)
    rw [hImg, hTotal] at h
    exact add_right_cancel (by simpa only [zero_add] using h)
  have hwt (s : Qubit × B) : 0 ≤ wgt s :=
    Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
  have ht' : t ∈ Finset.univ \ I := by
    simp only [I, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_image, true_and, not_exists]
    intro q hq
    exact ht q hq.symm
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hwt s)).mp hRest t ht'
  exact Complex.normSq_eq_zero.mp
    ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Complex.normSq_nonneg _)).mp hz r (Finset.mem_univ r))

private theorem row_profile_t4A (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u k : Qubit × B)
    (hT4 : Is3B3T4AGen ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),k) (p,u) ≠ 0) :
    RowProfile (localCircuit w) k := by
  obtain ⟨m,Q,U,F,Ψ,φ,hm,hQ,hQu,_,hU,hF,_,hΨ,hφ,_,_,hIn,hOut⟩ := hT4
  let W := localCircuit w
  obtain ⟨p,hp⟩ : ∃ p, k = m p := by
    by_contra! hn
    obtain ⟨a,b,r,hr⟩ := hTouch
    exact hr (hQu ▸ hOut (0,0) k hn a b r)
  subst k
  have sat (p : Path) (t : Qubit × B) (ht : ∀ q, t ≠ Q q) : columnBlock W (m p) t = 0 :=
    t4_saturated_rows W hWr m Q hQ U F hU (fun a => (hF a).2) Ψ hΨ φ hφ hIn p t ht
  refine ⟨m p, fun k hk _ => ?_⟩
  by_cases hRange : ∃ p', k = m p'
  · obtain ⟨p',rfl⟩ := hRange
    have hpp : p' ≠ p := fun h => hk (congrArg m h)
    let E : CMatrix Path Path := Matrix.single p p 1
    let P : CMatrix Path Path := Ψᴴ * E * Ψ
    have hE : E.IsHermitian := by
      ext i j
      simp only [E, Matrix.conjTranspose_apply, Matrix.single_apply, apply_ite star,
        star_one, star_zero, and_comm]
    have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Ψ hE
    have mul_proj (s : Path) (t : Qubit × B) :
        columnBlock W (m s) t * P = if s = p then columnBlock W (m s) t else 0 := by
      by_cases hQ' : ∃ q, t = Q q
      · obtain ⟨q,rfl⟩ := hQ'
        let A : CMatrix Path Path := fun ab j =>
          if j = s then U ab.1 q.1 * F q.1 ab.2 q.2 * φ q s else 0
        have hBlock : columnBlock W (m s) (Q q) = A * Ψ := by
          ext ⟨a,b⟩ r
          simpa [columnBlock, Matrix.mul_apply, A, W] using hIn q s a b r
        have hAE : A * E = if s = p then A else 0 := by
          ext i j
          rw [Matrix.mul_apply, Finset.sum_eq_single p]
          · by_cases hs : s = p
            · subst s
              by_cases hj : j = p
              · subst j
                simp [A,E]
              · simp [A,E,hj,Ne.symm hj]
            · simp [A,hs,Ne.symm hs]
          · intro j' _ hj'
            simp [E,Ne.symm hj']
          · simp
        rw [hBlock, show P = _ from rfl]
        calc
          (A * Ψ) * (Ψᴴ * E * Ψ) = (A * (Ψ * Ψᴴ) * E) * Ψ := by simp only [Matrix.mul_assoc]
          _ = _ := by rw [hΨ, Matrix.mul_one, hAE]; split <;> simp
      · push_neg at hQ'
        simp [sat s t hQ']
    refine Or.inr ⟨P,hP,fun t => ?_,fun t => by simpa [hpp] using mul_proj p' t⟩
    have hp := congrArg Matrix.conjTranspose (mul_proj p t)
    simpa only [if_pos rfl, Matrix.conjTranspose_mul, hP.eq] using hp
  · push_neg at hRange
    refine Or.inl (fun t => ?_)
    by_cases ht : ∃ q, t = Q q
    · obtain ⟨q,rfl⟩ := ht
      exact Or.inr (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ r => hOut q k hRange a b r)
    · push_neg at ht
      exact Or.inl (sat p t ht)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem row_profile_swap
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (m : Qubit × B)
    (h : RowProfile W m) : RowProfile (swapWholeMatrix W) m := by
  have hBlock (k t : Qubit × B) :
      columnBlock (swapWholeMatrix W) k t = swapPathMatrix (columnBlock W k t) := rfl
  have hMul (X Y : CMatrix Path Path) :
      swapPathMatrix (X * Y) = swapPathMatrix X * swapPathMatrix Y :=
    (Matrix.submatrix_mul_equiv X Y _ (Equiv.prodComm Qubit Qubit) _).symm
  have hAdj (X : CMatrix Path Path) : swapPathMatrix Xᴴ = (swapPathMatrix X)ᴴ := rfl
  have hZero : swapPathMatrix (0 : CMatrix Path Path) = 0 := rfl
  obtain ⟨n,hn⟩ := h
  refine ⟨n,fun k hk hkn => ?_⟩
  rcases hn k hk hkn with hd | ⟨P,hP,hL,hR⟩
  · refine Or.inl (fun t => ?_)
    rcases hd t with he | he
    · exact Or.inl (by rw [hBlock,he,hZero])
    · exact Or.inr (by rw [hBlock,he,hZero])
  · refine Or.inr ⟨swapPathMatrix P, ?_, ?_, ?_⟩
    · rw [Matrix.IsHermitian, ← hAdj, hP.eq]
    · intro t
      rw [hBlock, ← hAdj, ← hMul, hL]
    · intro t
      rw [hBlock, ← hMul, hR, hZero]

private theorem pair_word_row_profiles (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hPair : Is3B3PairWord ctx w) :
    ∀ m, RowProfile (localCircuit w) m := by
  intro m
  obtain ⟨u,a,b,p,hEntry⟩ : ∃ u a b p, localCircuit w ((a,b),m) (p,u) ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun hWr ((0,0),m)) ((0,0),m)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz] at h
  have hWr' : localCircuit (w.map LocalLetter.swap) * (localCircuit (w.map LocalLetter.swap))ᴴ = 1 := by
    rw [← localCircuit_swap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, hWr, swapWholeMatrix_one]
  have hEntry' : ∃ a' b' p', localCircuit (w.map LocalLetter.swap) ((a',b'),m) (p',u) ≠ 0 :=
    ⟨b,a,(p.2,p.1),by simpa only [← localCircuit_swap] using hEntry⟩
  have unswap (hs : RowProfile (localCircuit (w.map LocalLetter.swap)) m) :
      RowProfile (localCircuit w) m := by
    simpa only [← localCircuit_swap,swapWholeMatrix_involutive] using
      row_profile_swap (localCircuit (w.map LocalLetter.swap)) m hs
  rcases hPair u with h | h | h | h | h
  · obtain ⟨n,U,_,hU,_,hCol⟩ := h
    have he : m = n := by
      by_contra hn
      exact hEntry (by simp [hCol,hn])
    subst m
    exact row_profile_type1 _ hWr u n U hU hCol
  · exact row_profile_pairA ctx w hWr u m h ⟨a,b,p,hEntry⟩
  · exact unswap (row_profile_pairA ctx.swap _ hWr' u m h hEntry')
  · exact row_profile_t4A ctx w hWr u m h ⟨a,b,p,hEntry⟩
  · exact unswap (row_profile_t4A ctx.swap _ hWr' u m h hEntry')

/-- The adjoint of an admitted paired circuit pinches every off-diagonal
mediator matrix unit. The proof uses row geometry of the forward circuit. -/
theorem r3_3B3_pairWord_adjoint_offdiag_zero (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hGe3 : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w) :
    ∀ u v : Qubit × B, u ≠ v →
      partialTraceRight ((localCircuit w)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) *
        localCircuit w) = 0 := by
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  exact adjoint_offdiag_of_row_profiles ctx H hH hDiag hNe hKern c₀ hGe3 _ hW
    (pair_word_row_profiles ctx w (ctx.hG_unit _ hW).2 hPair)

/-- A single phase edge incident to a Type 1 prefix column forces
forward pinching after a split-or-local A append. -/
theorem r3_3B3_siteA_pinch_of_type1_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v : Qubit × B) (huv : u ≠ v) (hEdge : H v u ≠ 0) (hu : Is3B3T1 ctx w u) :
    let V := localLiftA g * localCircuit w
    (∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) ∧
    (∀ ρ : CMatrix (Qubit × B) (Qubit × B),
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ) =
        ∑ i, ρ i i • partialTraceRight
          (V * (ctx.ω.matrix ⊗ₖ Matrix.single i i 1) * Vᴴ)) := by
  dsimp only
  let V := localLiftA g * localCircuit w
  have hV : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  obtain ⟨C,_,hOff,hReturn⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern V hV
  have hz := r3_3B3_gw_offdiag_fwd2_T1 ctx H hH hDiag hNe hKern w hMem g hg S hSplit u v huv hu
  change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 at hz
  rw [hOff u v huv] at hz
  have hC : C = 0 := (smul_eq_zero.mp hz).resolve_left hEdge
  exact ⟨fun i j hij => by rw [hOff i j hij, hC, smul_zero],
    fun ρ => by rw [hReturn ρ, hC, smul_zero, add_zero]⟩

/-- A Type 1 target row on a phase edge also forces adjoint pinching.
The return works for any admitted circuit with the stated target row. -/
theorem r3_3B3_adjoint_pinch_of_type1_target_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (u m n : Qubit × B) (hmn : m ≠ n) (hEdge : H n m ≠ 0)
    (U : CMatrix Path Path) (hU : U * Uᴴ = 1)
    (hCol : ∀ i j k, localCircuit w (i,k) (j,u) = if k = m then U i j else 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight ((localCircuit w)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) *
        localCircuit w) = 0 := by
  let W := localCircuit w
  have hW : W ∈ ctx.G := localCircuit_mem_G_of_3B3 ctx w hMem
  have hWr := (ctx.hG_unit _ hW).2
  have hz : partialTraceRight (Wᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single m n 1) * Wᴴᴴ) = 0 := by
    rw [adjoint_readout]
    apply Finset.sum_eq_zero
    intro t _
    by_cases ht : t = u
    · subst t
      have h : columnBlock W n u = 0 :=
        columnBlock_eq_zero_of_entries fun p q => by simp [W,hCol,hmn.symm]
      simp [h]
    · have h : columnBlock W m t = 0 := columnBlock_eq_zero_of_entries fun p q =>
        r3_3B3_T1_row_sat W hWr u m U hU hCol p q t ht
      simp [h]
  obtain ⟨C,_,hOff,_⟩ :=
    r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern Wᴴ (ctx.hG_adj _ hW)
  rw [hOff m n hmn] at hz
  have hC : C = 0 := (smul_eq_zero.mp hz).resolve_left hEdge
  intro i j hij
  simpa only [hC, smul_zero, Matrix.conjTranspose_conjTranspose] using hOff i j hij

/-- The Type 1 edge test implies PPT for every positive mediator input
after a single split from a paired prefix. -/
theorem r3_3B3_siteA_ppt_of_type1_edge (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v : Qubit × B) (huv : u ≠ v) (hEdge : H v u ≠ 0) (hu : Is3B3T1 ctx w u)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    let V := localLiftA g * localCircuit w
    (Classification.partialTranspose
      (partialTraceRight (V * (ctx.ω.matrix ⊗ₖ ρ) * Vᴴ))).PosSemidef := by
  dsimp only
  let V := localLiftA g * localCircuit w
  let f (i : Qubit × B) := partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i i 1) * Vᴴ)
  have hP := (r3_3B3_siteA_pinch_of_type1_edge ctx H hH hDiag hNe hKern
    w hMem g hg S hSplit u v huv hEdge hu).2 ρ
  rw [hP]
  change (Classification.partialTranspose (∑ i, ρ i i • f i)).PosSemidef
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  rw [Classification.partialTranspose_sum]
  apply Matrix.posSemidef_sum
  intro i _
  obtain ⟨hRe,hIm⟩ := RCLike.nonneg_iff.mp (hρ.diag_nonneg (i := i))
  have he : ρ i i = ((ρ i i).re : ℂ) := Complex.ext rfl hIm
  have hs : ((ρ i i).re : ℂ) • f i = (ρ i i).re • f i := by
    ext p q
    simp [Complex.real_smul]
  rw [he, hs, Classification.partialTranspose_smul]
  exact (r3_3B3_pairWord_siteA_basis_ppt ctx w hPair g hgr S hSplit i).smul hRe

private theorem forward_readout {M : Type*} [Fintype M] [DecidableEq M]
    (ω : CMatrix Path Path) (W : CMatrix (Whole M) (Whole M)) (u v : M) :
    partialTraceRight (W * (ω ⊗ₖ Matrix.single u v (1 : ℂ)) * Wᴴ) =
      ∑ k : M, columnBlock W k u * ω * (columnBlock W k v)ᴴ := by
  have hb (k t : M) : columnBlock Wᴴ t k = (columnBlock W k t)ᴴ := rfl
  simpa only [hb, Matrix.conjTranspose_conjTranspose] using adjoint_readout ω Wᴴ u v

omit [DecidableEq B] [Nonempty B] in
private theorem siteA_product_entry
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (a b : Qubit) (k u : Qubit × B) (p : Path) :
    (localLiftA g * W) ((a,b),k) (p,u) =
      ∑ d : Qubit, ∑ m : Qubit × B, g (a,k) (d,m) * W ((d,b),m) (p,u) := by
  simp only [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Path) (α₂ := Qubit × B),
    Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit), localLiftA_apply]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.sum_eq_single b]
  · simp
  · intro y _ hy
    simp [Ne.symm hy]
  · simp

private theorem isZNorm2_of_row_product_zero (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (hz : U 0 0 * star (U 0 1) = 0) : IsZNorm2 U := by
  have hUr := mul_eq_one_comm.mp hU
  have hOff : U 0 0 * star (U 1 0) + U 0 1 * star (U 1 1) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply]
      using congrFun (congrFun hUr 0) 1
  have hNorm : U 0 0 * star (U 0 0) + U 0 1 * star (U 0 1) = 1 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
      using congrFun (congrFun hUr 0) 0
  rcases mul_eq_zero.mp hz with h₀ | h₁
  · have hne : U 0 1 ≠ 0 := fun he => by simp [h₀, he] at hNorm
    have h := (mul_eq_zero.mp (by simpa [h₀] using hOff : U 0 1 * star (U 1 1) = 0)).resolve_left hne
    exact Or.inl ⟨h₀, star_eq_zero.mp h⟩
  · have h₁' := star_eq_zero.mp h₁
    have hne : U 0 0 ≠ 0 := fun he => by simp [h₁', he] at hNorm
    have h := (mul_eq_zero.mp (by simpa [h₁'] using hOff : U 0 0 * star (U 1 0) = 0)).resolve_left hne
    exact Or.inr ⟨h₁', star_eq_zero.mp h⟩

/-- For an internal split of a paired-A tile, the single forward partner
comparison forces the incoming A frame to be computational. The
off-diagonal leg density of the rank-three source detects any rotation. -/
theorem r3_3B3_internal_split_ZNorm_of_forward (ctx : QuantumContext B)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ)
    (hu : ∀ a b k p, W ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, W ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n : Qubit → Qubit × B) (hn : Function.Injective n)
    (φ ψ : Qubit → ℂ) (hφ : φ 0 * star (φ 0) = 1) (hψ : ψ 0 * star (ψ 0) = 1)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hg₀ : ∀ a k d, g (a,k) (d,m₀) = if a = c ∧ k = n d then φ d else 0)
    (hg₁ : ∀ a k d, g (a,k) (d,m₁) = if a = 1-c ∧ k = n d then ψ d else 0)
    (hFwd : let V := localLiftA g * W
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0) :
    IsZNorm2 U := by
  let V := localLiftA g * W
  have hcolor : 1-c ≠ c := by fin_cases c <;> decide
  have hEntry (t : Qubit × B) (e : Qubit) (K₀ K₁ : Matrix Qubit Path ℂ)
      (h : ∀ a b k p, W ((a,b),k) (p,t) = if k = m₀ then U a e * K₀ b p
        else if k = m₁ then U a e * K₁ b p else 0) (a b : Qubit) (k : Qubit × B) (p : Path) :
      V ((a,b),k) (p,t) =
        ∑ d, ((if a = c ∧ k = n d then φ d else 0) * (U d e * K₀ b p) +
          (if a = 1-c ∧ k = n d then ψ d else 0) * (U d e * K₁ b p)) := by
    change (localLiftA g * W) ((a,b),k) (p,t) = _
    rw [siteA_product_entry]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({m₀,m₁} : Finset (Qubit × B)))]
    · rw [Finset.sum_insert (by simp [hm]), Finset.sum_singleton]
      simp [h,hm.symm,hg₀,hg₁]
    · intro j _ hj
      have hz : j ≠ m₀ ∧ j ≠ m₁ := by simpa using hj
      simp [h,hz.1,hz.2]
  have hu' (d b : Qubit) (p : Path) :
      V ((c,b),n d) (p,u) = φ d * (U d 0 * L₀ b p) := by
    rw [hEntry u 0 L₀ L₁ hu, Finset.sum_eq_single d]
    · simp [hcolor.symm]
    · intro a _ ha
      have hnd : n d ≠ n a := fun he => ha (hn he).symm
      simp [hnd]
    · simp
  have hv' (d b : Qubit) (p : Path) :
      V ((1-c,b),n d) (p,v) = -(ψ d * (U d 1 * (J * L₁) b p)) := by
    rw [hEntry v 1 (J * L₀) (-(J * L₁)) (by simpa only [Matrix.neg_apply,mul_neg] using hv),
      Finset.sum_eq_single d]
    · simp [hcolor]
    · intro a _ ha
      have hnd : n d ≠ n a := fun he => ha (hn he).symm
      simp [hnd]
    · simp
  have hout (k : Qubit × B) (hk : ∀ d, k ≠ n d) : columnBlock V k u = 0 :=
    columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => by simp [hEntry u 0 L₀ L₁ hu,hk]
  let D := L₀ * ctx.ω.matrix * (J * L₁)ᴴ
  have hD : D ≠ 0 := by
    obtain ⟨hL₀,hL₁,h₀₁,hL⟩ := pair_leg_coisometries L₀ L₁ hComp
    have hN := (r3_3B3_eq_omega_det_B_and_off_ne_zero ctx.ω.matrix ctx.ω.positive
      ctx.ω.trace_one hr3 hEqA hEqB L₀ L₁ hL₀ hL₁ h₀₁ hL hEq).2
    intro hz
    apply hN
    simpa only [D, Matrix.conjTranspose_mul, Matrix.mul_assoc, hJ, Matrix.mul_one, Matrix.zero_mul] using
      congrArg (fun A : CMatrix Qubit Qubit => A * J) hz
  obtain ⟨b,b',hbb'⟩ : ∃ b b', D b b' ≠ 0 := by
    by_contra! hz
    exact hD (Matrix.ext hz)
  let f (k : Qubit × B) := columnBlock V k u * ctx.ω.matrix * (columnBlock V k v)ᴴ
  have hSum : (∑ k, f k) = ∑ d : Qubit, f (n d) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image n))]
    · exact Finset.sum_image (fun _ _ _ _ he => hn he)
    · intro k _ hk
      change columnBlock V k u * ctx.ω.matrix * (columnBlock V k v)ᴴ = 0
      rw [hout k (fun d he => hk (Finset.mem_image.mpr ⟨d,Finset.mem_univ d,he.symm⟩)),
        Matrix.zero_mul,Matrix.zero_mul]
  have hAt (d : Qubit) :
      f (n d) (c,b) (1-c,b') =
        -(φ d * star (ψ d) * (U d 0 * star (U d 1))) * D b b' := by
    simp only [f,D,Matrix.mul_apply,Matrix.conjTranspose_apply,columnBlock,Matrix.of_apply,
      hu',hv',star_neg,Finset.sum_mul,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hPull :
        (∑ x, ψ d * (U d 1 * (J b' x * L₁ x i))) =
          (ψ d * U d 1) * (∑ x, J b' x * L₁ x i) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [hPull]
    simp only [star_mul']
    ring
  change partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 at hFwd
  rw [forward_readout] at hFwd
  change (∑ k, f k) = 0 at hFwd
  rw [hSum] at hFwd
  have he := congrFun (congrFun hFwd (c,b)) (1-c,b')
  simp only [Matrix.sum_apply,Matrix.zero_apply,hAt,Fin.sum_univ_two] at he
  have hOff : U 0 0 * star (U 0 1) + U 1 0 * star (U 1 1) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, Matrix.one_apply,
      mul_comm] using congrFun (congrFun hU 1) 0
  have hPhase' : φ 1 * star (ψ 1) = -(φ 0 * star (ψ 0)) := by
    simpa only [mul_comm] using hPhase
  have hz : (2 * (φ 0 * star (ψ 0) * D b b')) * (U 0 0 * star (U 0 1)) = 0 := by
    rw [hPhase'] at he
    linear_combination -he + (φ 0 * star (ψ 0) * D b b') * hOff
  have hφ' : φ 0 ≠ 0 := fun h => by simp [h] at hφ
  have hψ' : star (ψ 0) ≠ 0 := fun h => by simp [h] at hψ
  exact isZNorm2_of_row_product_zero U hU
    ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hφ' hψ') hbb')))

/-- A rank-three paired-A column returns to Type 1 under an internal
split once its forward comparison with the old partner vanishes. -/
theorem r3_3B3_internal_split_type1_of_forward (ctx : QuantumContext B)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hMem : ∀ l ∈ w ++ [.siteA g], l.toMatrix ∈ ctx.G)
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ)
    (hu : ∀ a b k p, localCircuit w ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n : Qubit → Qubit × B) (hn : Function.Injective n)
    (φ ψ : Qubit → ℂ) (hφ : ∀ d, φ d * star (φ d) = 1) (hψ : ∀ d, ψ d * star (ψ d) = 1)
    (hPhase : star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0))
    (hg₀ : ∀ a k d, g (a,k) (d,m₀) = if a = c ∧ k = n d then φ d else 0)
    (hg₁ : ∀ a k d, g (a,k) (d,m₁) = if a = 1-c ∧ k = n d then ψ d else 0)
    (hFwd : let V := localLiftA g * localCircuit w
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0) :
    Is3B3T1 ctx (w ++ [.siteA g]) u := by
  have hZ := r3_3B3_internal_split_ZNorm_of_forward ctx hr3 hEqA hEqB _ g u v m₀ m₁ hm
    U J hU hJ L₀ L₁ hComp hEq hu hv c n hn φ ψ (hφ 0) (hψ 0) hPhase hg₀ hg₁ hFwd
  exact r3_3B3_pairFixedA_step_siteA_internal_of_split_pair ctx w u m₀ m₁
    U hZ L₀ L₁ hu hEq g hMem c (n 0) (n 1) (fun he => zero_ne_one (hn he)) hm
    (φ 0) (φ 1) (ψ 0) (ψ 1) (hφ 0) (hφ 1) (hψ 0) (hψ 1)
    (fun a k => hg₀ a k 0) (fun a k => hg₀ a k 1) (fun a k => hg₁ a k 0) (fun a k => hg₁ a k 1)

open private colorFrame colorFrame_unitary colorFrame_compression pairRayEmbedding_mul
  unitary_leg_sum from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

/-- The two outputs of a split adjacent to a Type 1 column cannot have
all of their other rows factoring through the same two-dimensional
path space. The adjoint comparison would equate an invertible cross
between complementary planes to an operator supported in one plane. -/
theorem r3_3B3_adjoint_pinch_excludes_rank_two_crossing (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u n₀ n₁ : Qubit × B) (c : Qubit)
    (M₀ M₁ L : Matrix Qubit Path ℂ)
    (hComp : M₀ᴴ * M₀ + M₁ᴴ * M₁ = 1) (hL : L * Lᴴ = 1)
    (h₀ : columnBlock V n₀ u = pairRayEmbedding (colorFrame c) 0 * M₀)
    (h₁ : columnBlock V n₁ u = pairRayEmbedding (colorFrame c) 0 * M₁)
    (hOther : ∀ t ≠ u, ∃ A₀ A₁ : Matrix Path Qubit ℂ,
      columnBlock V n₀ t = A₀ * L ∧ columnBlock V n₁ t = A₁ * L)
    (hAdj : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    False := by
  classical
  let E := pairRayEmbedding (colorFrame c) 0
  let R := Eᴴ * ctx.ω.matrix * E
  have hR : R.det ≠ 0 := by
    change (Eᴴ * ctx.ω.matrix * E).det ≠ 0
    rw [colorFrame_compression ctx.ω.matrix c 0 hEq]
    exact (r3_3B3_equatorial_block_isUnit ctx hEq hSlice).ne_zero
  let T : Finset (Qubit × B) := Finset.univ.erase u
  have hRoute (t : {t // t ∈ T}) : ∃ A₀ A₁ : Matrix Path Qubit ℂ,
      columnBlock V n₀ t.val = A₀ * L ∧ columnBlock V n₁ t.val = A₁ * L :=
    hOther t.val (Finset.mem_erase.mp t.property).1
  choose A₀ A₁ hA using hRoute
  let F (t : Qubit × B) : CMatrix Qubit Qubit :=
    if ht : t ∈ T then (A₀ ⟨t,ht⟩)ᴴ * ctx.ω.matrix * A₁ ⟨t,ht⟩ else 0
  let S := ∑ t ∈ T, F t
  let f (t : Qubit × B) := (columnBlock V n₀ t)ᴴ * ctx.ω.matrix * columnBlock V n₁ t
  have hS : ∑ t ∈ T, f t = Lᴴ * S * L := by
    simp only [S, Matrix.mul_sum, Matrix.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    change (columnBlock V n₀ t)ᴴ * ctx.ω.matrix * columnBlock V n₁ t = Lᴴ * F t * L
    rw [(hA ⟨t,ht⟩).1, (hA ⟨t,ht⟩).2]
    simp only [F,dif_pos ht, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hz : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * Vᴴᴴ) = 0 := by
    simpa only [Matrix.conjTranspose_conjTranspose] using hAdj
  rw [adjoint_readout] at hz
  change (∑ t, f t) = 0 at hz
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u)] at hz
  change f u + ∑ t ∈ T, f t = 0 at hz
  rw [hS] at hz
  have hu : f u = M₀ᴴ * R * M₁ := by
    simp only [f, h₀, h₁, R, E, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have he : M₀ᴴ * R * M₁ = Lᴴ * (-S) * L := by
    rw [hu] at hz
    rw [eq_neg_of_add_eq_zero_left hz, Matrix.mul_neg, Matrix.neg_mul]
  obtain ⟨hM₀,hM₁,hOrth,_⟩ := pair_leg_coisometries M₀ M₁ hComp
  exact r3_3B3_type1_not_rank2_proj M₀ M₁ L R (-S) hM₀ hM₁ hOrth hComp hR hL he

private def HasRankTwoRowFactor
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (j : Qubit × B) : Prop :=
  ∃ L : Matrix Qubit Path ℂ, L * Lᴴ = 1 ∧
    ∀ t, ∃ A : Matrix Path Qubit ℂ, columnBlock W j t = A * L

private theorem rankTwoFactor_pairA (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u m : Qubit × B)
    (hA : Is3B3PairFixedA ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) :
    HasRankTwoRowFactor (localCircuit w) m := by
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA
  have hReach : m = m₀ ∨ m = m₁ := by
    by_contra! hz
    obtain ⟨a,b,p,h⟩ := hTouch
    exact h (by simp [hu,hz.1,hz.2])
  obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have row (j : Qubit × B) (L : Matrix Qubit Path ℂ)
      (hL : L * Lᴴ = 1) (s : ℂ) (hs : s * star s = 1)
      (hUj : ∀ a b p, localCircuit w ((a,b),j) (p,u) = U a 0 * L b p)
      (hVj : ∀ a b p, localCircuit w ((a,b),j) (p,v) = s * (U a 1 * (J * L) b p)) :
      HasRankTwoRowFactor (localCircuit w) j := by
    refine ⟨L,hL,fun t => ?_⟩
    by_cases htu : t = u
    · subst t
      refine ⟨pairRayEmbedding U 0, ?_⟩
      ext ⟨a,b⟩ p
      exact (hUj a b p).trans (pairRayEmbedding_mul U 0 L a b p).symm
    · by_cases htv : t = v
      · subst t
        refine ⟨s • (pairRayEmbedding U 1 * J), ?_⟩
        rw [Matrix.smul_mul, Matrix.mul_assoc]
        ext ⟨a,b⟩ p
        simpa only [columnBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,pairRayEmbedding_mul]
          using hVj a b p
      · refine ⟨0, ?_⟩
        rw [Matrix.zero_mul]
        exact columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p =>
          r3_3B3_T2A_row_sat _ hWr u v j hvu U J (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ)
            L hL s hs hUj hVj a b p t htu htv
  rcases hReach with h | h
  · subst m
    exact row m₀ L₀ hL₀ 1 (by simp) (fun a b p => by simp [hu]) (fun a b p => by simp [hv])
  · subst m
    exact row m₁ L₁ hL₁ (-1) (by simp)
      (fun a b p => by simp [hu,hm.symm]) (fun a b p => by simp [hv,hm.symm])

private theorem rankTwoFactor_t4A (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u k : Qubit × B)
    (hT4 : Is3B3T4AGen ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),k) (p,u) ≠ 0) :
    HasRankTwoRowFactor (localCircuit w) k := by
  obtain ⟨m,Q,U,F,Ψ,φ,_,hQ,hQu,_,hU,hF,_,hΨ,hφ,_,_,hIn,hOut⟩ := hT4
  obtain ⟨p,hp⟩ : ∃ p, k = m p := by
    by_contra! hn
    obtain ⟨a,b,r,hr⟩ := hTouch
    exact hr (hQu ▸ hOut (0,0) k hn a b r)
  subst k
  let f (d : Qubit) : Path := (d + p.1,p.2)
  have hf : Function.Injective f := by
    intro a b h
    exact add_right_cancel (congrArg Prod.fst h)
  have hfp : f 0 = p := by simp [f]
  let L : Matrix Qubit Path ℂ := Ψ.submatrix f id
  refine ⟨L, ?_, fun t => ?_⟩
  · ext d e
    have he := congrFun (congrFun hΨ (f d)) (f e)
    simpa [L, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, hf.eq_iff] using he
  · by_cases ht : ∃ q, t = Q q
    · obtain ⟨q,rfl⟩ := ht
      let A : Matrix Path Qubit ℂ := fun ab d =>
        if d = 0 then U ab.1 q.1 * F q.1 ab.2 q.2 * φ q p else 0
      refine ⟨A, ?_⟩
      ext ⟨a,b⟩ r
      simpa [columnBlock,L,A,hfp,Matrix.mul_apply,Fin.sum_univ_two]
        using hIn q p a b r
    · push_neg at ht
      exact ⟨0, by simpa only [Matrix.zero_mul] using
        t4_saturated_rows _ hWr m Q hQ U F hU (fun a => (hF a).2) Ψ hΨ φ hφ hIn p t ht⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rankTwoFactor_swap
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (m : Qubit × B)
    (h : HasRankTwoRowFactor W m) : HasRankTwoRowFactor (swapWholeMatrix W) m := by
  obtain ⟨L,hL,hA⟩ := h
  let e := Equiv.prodComm Qubit Qubit
  let L' : Matrix Qubit Path ℂ := L.submatrix id e
  refine ⟨L', ?_, fun t => ?_⟩
  · change L.submatrix id e * (L.submatrix id e)ᴴ = 1
    rw [Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, hL]
    rfl
  · obtain ⟨A,hA⟩ := hA t
    refine ⟨A.submatrix e id, ?_⟩
    change (columnBlock W m t).submatrix e e = A.submatrix e id * L'
    rw [hA]
    rfl

private theorem row_factor_or_type1 (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hPair : Is3B3PairWord ctx w) (m : Qubit × B) :
    (∃ u U, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      (Classification.partialTranspose (U * ctx.ω.matrix * Uᴴ)).PosSemidef ∧
      ∀ p q k, localCircuit w (p,k) (q,u) = if k = m then U p q else 0) ∨
    HasRankTwoRowFactor (localCircuit w) m := by
  obtain ⟨u,a,b,p,hEntry⟩ : ∃ u a b p, localCircuit w ((a,b),m) (p,u) ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun hWr ((0,0),m)) ((0,0),m)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz] at h
  have hWr' : localCircuit (w.map LocalLetter.swap) * (localCircuit (w.map LocalLetter.swap))ᴴ = 1 := by
    rw [← localCircuit_swap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, hWr, swapWholeMatrix_one]
  have hEntry' : ∃ a' b' p', localCircuit (w.map LocalLetter.swap) ((a',b'),m) (p',u) ≠ 0 :=
    ⟨b,a,(p.2,p.1),by simpa only [← localCircuit_swap] using hEntry⟩
  have unswap (hs : HasRankTwoRowFactor (localCircuit (w.map LocalLetter.swap)) m) :
      HasRankTwoRowFactor (localCircuit w) m := by
    simpa only [← localCircuit_swap,swapWholeMatrix_involutive] using
      rankTwoFactor_swap _ m hs
  rcases hPair u with h | h | h | h | h
  · obtain ⟨n,U,hUl,hUr,hPPT,hCol⟩ := h
    have he : m = n := by
      by_contra hn
      exact hEntry (by simp [hCol,hn])
    subst m
    exact Or.inl ⟨u,U,hUl,hUr,hPPT,hCol⟩
  · exact Or.inr (rankTwoFactor_pairA ctx w hWr u m h ⟨a,b,p,hEntry⟩)
  · exact Or.inr (unswap (rankTwoFactor_pairA ctx.swap _ hWr' u m h hEntry'))
  · exact Or.inr (rankTwoFactor_t4A ctx w hWr u m h ⟨a,b,p,hEntry⟩)
  · exact Or.inr (unswap (rankTwoFactor_t4A ctx.swap _ hWr' u m h hEntry'))

omit [Nonempty B] in
private theorem siteA_split_selected_entry
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (n m j : Qubit × B) (c d : Qubit) (φ ψ : ℂ)
    (hRow : Is3B3ASplitOutput g n m j c d φ ψ)
    (a b : Qubit) (t : Qubit × B) (p : Path) :
    (localLiftA g * W) ((a,b),n) (p,t) =
      if a = c then φ * W ((d,b),m) (p,t) else ψ * W ((d,b),j) (p,t) := by
  unfold Is3B3ASplitOutput at hRow
  rw [siteA_product_entry, Finset.sum_eq_single d]
  · by_cases ha : a = c <;> simp [hRow,ha]
  · intro e _ he
    simp [hRow,he]
  · simp

omit [Nonempty B] in
private theorem split_row_from_type1
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u n m j : Qubit × B) (hmj : j ≠ m)
    (U : CMatrix Path Path) (hCol : ∀ i r k, W (i,k) (r,u) = if k = m then U i r else 0)
    (c d : Qubit) (φ ψ : ℂ) (hRow : Is3B3ASplitOutput g n m j c d φ ψ) :
    columnBlock (localLiftA g * W) n u =
      pairRayEmbedding (colorFrame c) 0 * (Matrix.of fun b p => φ * U (d,b) p) := by
  ext ⟨a,b⟩ p
  change (localLiftA g * W) ((a,b),n) (p,u) = _
  rw [siteA_split_selected_entry W g n m j c d φ ψ hRow, pairRayEmbedding_mul]
  by_cases ha : a = c <;> simp [colorFrame,ha,hCol,hmj]

omit [Nonempty B] in
private theorem split_row_from_other_type1
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (v n m j : Qubit × B) (hmj : j ≠ m)
    (U : CMatrix Path Path) (hCol : ∀ i r k, W (i,k) (r,v) = if k = j then U i r else 0)
    (c d : Qubit) (φ ψ : ℂ) (hRow : Is3B3ASplitOutput g n m j c d φ ψ) :
    columnBlock (localLiftA g * W) n v =
      pairRayEmbedding (colorFrame c) 1 * (Matrix.of fun b p => ψ * U (d,b) p) := by
  ext ⟨a,b⟩ p
  change (localLiftA g * W) ((a,b),n) (p,v) = _
  rw [siteA_split_selected_entry W g n m j c d φ ψ hRow, pairRayEmbedding_mul]
  have ha' : a = 1-c ↔ a ≠ c := by fin_cases a <;> fin_cases c <;> decide
  have hc : c ≠ 1-c := by fin_cases c <;> decide
  by_cases ha : a = c
  · simp [colorFrame,ha,hc,hCol,hmj.symm]
  · simp [colorFrame,ha,ha',hCol]

/-- Once the two adjoint outputs of a split pinching test vanish, a
split Type 1 column can only be paired with another Type 1 column. -/
theorem r3_3B3_split_type1_has_type1_partner (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u m j n₀ n₁ : Qubit × B) (hmj : j ≠ m)
    (U : CMatrix Path Path) (hUl : Uᴴ * U = 1) (hUr : U * Uᴴ = 1)
    (hCol : ∀ i r k, localCircuit w (i,k) (r,u) = if k = m then U i r else 0)
    (c : Qubit) (φ₀ φ₁ ψ₀ ψ₁ : ℂ)
    (hφ₀ : φ₀ * star φ₀ = 1) (hφ₁ : φ₁ * star φ₁ = 1)
    (hRow₀ : Is3B3ASplitOutput g n₀ m j c 0 φ₀ ψ₀)
    (hRow₁ : Is3B3ASplitOutput g n₁ m j c 1 φ₁ ψ₁)
    (hAdj : let V := localLiftA g * localCircuit w
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    ∃ v ≠ u, ∃ U' : CMatrix Path Path, U'ᴴ * U' = 1 ∧ U' * U'ᴴ = 1 ∧
      (Classification.partialTranspose (U' * ctx.ω.matrix * U'ᴴ)).PosSemidef ∧
      ∀ p q k, localCircuit w (p,k) (q,v) = if k = j then U' p q else 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  rcases row_factor_or_type1 ctx w hWr hPair j with ⟨v,U',hUl',hUr',hPPT,hV⟩ | ⟨L,hL,hFac⟩
  · refine ⟨v, ?_, U',hUl',hUr',hPPT,hV⟩
    intro he
    subst v
    have hz : U' = 0 := by
      ext a b
      simpa [hV,hmj] using (hCol a b j)
    rw [hz, Matrix.zero_mul] at hUr'
    exact zero_ne_one hUr'
  · exfalso
    let K₀ : Matrix Qubit Path ℂ := Matrix.of fun b p => φ₀ * U (0,b) p
    let K₁ : Matrix Qubit Path ℂ := Matrix.of fun b p => φ₁ * U (1,b) p
    have h₀ : columnBlock V n₀ u = pairRayEmbedding (colorFrame c) 0 * K₀ :=
      split_row_from_type1 W g u n₀ m j hmj U hCol c 0 φ₀ ψ₀ hRow₀
    have h₁ : columnBlock V n₁ u = pairRayEmbedding (colorFrame c) 0 * K₁ :=
      split_row_from_type1 W g u n₁ m j hmj U hCol c 1 φ₁ ψ₁ hRow₁
    have hComp : K₀ᴴ * K₀ + K₁ᴴ * K₁ = 1 := unitary_leg_sum U hUl φ₀ φ₁ hφ₀ hφ₁
    have row (t : Qubit × B) (ht : t ≠ u) (n : Qubit × B) (d : Qubit) (φ ψ : ℂ)
        (hRoute : Is3B3ASplitOutput g n m j c d φ ψ) :
        ∃ A : Matrix Path Qubit ℂ, columnBlock V n t = A * L := by
      obtain ⟨A, hA⟩ := hFac t
      let P : Matrix Path Qubit ℂ := fun ab x => if ab.1 = c then 0 else ψ * A (d,ab.2) x
      refine ⟨P, ?_⟩
      ext ⟨a,b⟩ p
      change (localLiftA g * W) ((a,b),n) (p,t) = _
      rw [siteA_split_selected_entry W g n m j c d φ ψ hRoute]
      have hm : W ((d,b),m) (p,t) = 0 := r3_3B3_T1_row_sat W hWr u m U hUr hCol (d,b) p t ht
      have hj : W ((d,b),j) (p,t) = (A * L) (d,b) p :=
        congrFun (congrFun hA (d,b)) p
      rw [hm,hj]
      by_cases ha : a = c <;> simp [P,ha, Matrix.mul_apply, mul_assoc, mul_add]
    refine r3_3B3_adjoint_pinch_excludes_rank_two_crossing ctx hEq hSlice V u n₀ n₁ c K₀ K₁ L
      hComp hL h₀ h₁ (fun t ht => ?_) hAdj
    obtain ⟨A₀,hA₀⟩ := row t ht n₀ 0 φ₀ ψ₀ hRow₀
    obtain ⟨A₁,hA₁⟩ := row t ht n₁ 1 φ₁ ψ₁ hRow₁
    exact ⟨A₀,A₁,hA₀,hA₁⟩

/-- A Type 1 column of a mixed paired prefix is closed under the append
once the adjoint of the appended word pinches. This includes both the
local branch and the split opening into a paired-A column. -/
theorem r3_3B3_siteA_step_type1_of_adjoint (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w) (u : Qubit × B) (hType : Is3B3T1 ctx w u)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ n₀ n₁ : Qubit × B, n₀ ≠ n₁ →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n₀ n₁ 1) * V) = 0) :
    Is3B3T1 ctx (w ++ [.siteA g]) u ∨ Is3B3PairFixedA ctx (w ++ [.siteA g]) u := by
  let V := localLiftA g * localCircuit w
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have hWr := (ctx.hG_unit _ (localCircuit_mem_G_of_3B3 ctx w hMem)).2
  have hgr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hCircuit : localCircuit (w ++ [.siteA g]) = V := by
    simp only [V,localCircuit_append,localCircuit,LocalLetter.toMatrix,Matrix.one_mul]
  obtain ⟨m,U,hUl,hUr,hPPT,hCol⟩ := hType
  by_cases hs : m ∈ S
  · obtain ⟨j,c,n,φ,ψ,hjm,_,hn,hPhase,hRow⟩ :=
      r3_3B3_split_output_rows g hgr S hSplit m hs
    have hn' : n 0 ≠ n 1 := fun h => zero_ne_one (hn h)
    have hCross := hAdj (n 0) (n 1) hn'
    obtain ⟨v,hvu,U',hl',hr',_,hCol'⟩ :=
      r3_3B3_split_type1_has_type1_partner ctx hEq hSlice w hWr hPair g u m j (n 0) (n 1) hjm
        U hUl hUr hCol c (φ 0) (φ 1) (ψ 0) (ψ 1) (hPhase 0).1 (hPhase 1).1
        (hRow 0) (hRow 1) hCross
    let K (d : Qubit) : Matrix Qubit Path ℂ := Matrix.of fun b p => φ d * U (d,b) p
    let L (d : Qubit) : Matrix Qubit Path ℂ := Matrix.of fun b p => ψ d * U' (d,b) p
    obtain ⟨hK₀,hK₁,_,_⟩ := pair_leg_coisometries (K 0) (K 1)
      (unitary_leg_sum U hUl _ _ (hPhase 0).1 (hPhase 1).1)
    obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries (L 0) (L 1)
      (unitary_leg_sum U' hl' _ _ (hPhase 0).2 (hPhase 1).2)
    have hu (d : Qubit) : columnBlock V (n d) u = pairRayEmbedding (colorFrame c) 0 * K d :=
      split_row_from_type1 _ g u (n d) m j hjm U hCol c d (φ d) (ψ d) (hRow d)
    have hv (d : Qubit) : columnBlock V (n d) v = pairRayEmbedding (colorFrame c) 1 * L d :=
      split_row_from_other_type1 _ g v (n d) m j hjm U' hCol' c d (φ d) (ψ d) (hRow d)
    have hSat (d : Qubit) (t : Qubit × B) (htu : t ≠ u) (htv : t ≠ v) :
        columnBlock V (n d) t = 0 := by
      apply columnBlock_eq_zero_of_entries
      rintro ⟨a,b⟩ p
      rw [show V = localLiftA g * localCircuit w from rfl]
      rw [siteA_split_selected_entry _ g (n d) m j c d (φ d) (ψ d) (hRow d)]
      rw [r3_3B3_T1_row_sat _ hWr u m U hUr hCol (d,b) p t htu,
        r3_3B3_T1_row_sat _ hWr v j U' hr' hCol' (d,b) p t htv]
      simp
    have hC := colorFrame_compression ctx.ω.matrix c
    refine Or.inr (r3_3B3_pairFixedA_of_routed_legs ctx _ (by rw [hCircuit]; exact (ctx.hG_unit _ hVG).1)
      u v v (n 0) (n 1) hvu hn' (colorFrame c) (colorFrame_unitary c)
      ((hC 0 hEq).trans (hC 1 hEq).symm) (by rw [hC 0 hEq]; exact r3_3B3_equatorial_block_isUnit ctx hEq hSlice)
      (K 0) (K 1) (L 0) (L 1) hK₀ hK₁ hL₀ hL₁
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_)
    · rw [hCircuit]; exact hu 0
    · rw [hCircuit]; exact hu 1
    · rw [hCircuit]; exact hv 0
    · rw [hCircuit]; exact hv 1
    · rw [hCircuit]; exact hSat 0
    · rw [hCircuit]; exact hSat 1
    · rw [hCircuit]
      exact r3_3B3_gw_offdiag_fwd2_T1 ctx H hH hDiag hNe hKern w hMem g hg S hSplit
        u v hvu.symm ⟨m,U,hUl,hUr,hPPT,hCol⟩
    · rw [hCircuit]; exact hCross
  · obtain ⟨n,A,hAl,hAr,hA⟩ := hSplit.1 m hs
    exact Or.inl (r3_3B3_step_siteA_T1_local ctx w u m n U hUl hUr hPPT hCol g A hAl hAr hA)

open private fixed_A_cross_term from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close

omit [DecidableEq B] [Nonempty B] in
private theorem siteB_product_entry
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (a b : Qubit) (k u : Qubit × B) (p : Path) :
    (localLiftB g * W) ((a,b),k) (p,u) =
      ∑ d : Qubit, ∑ m : Qubit × B, g (b,k) (d,m) * W ((a,d),m) (p,u) := by
  rcases p with ⟨x,y⟩
  have h := siteA_product_entry (swapWholeMatrix W) g b a k u (y,x)
  rw [← localLiftB_swap, ← swapWholeMatrix_mul] at h
  exact h

/-- A split on the active path cannot touch only one leg of a pair that
has a fixed spectator. The surviving local leg gives an invertible
matrix on the active qubit, while the split leg has a zero row there. -/
theorem r3_3B3_pairFixedA_siteB_second_leg_split (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hr3 : Module.finrank ℂ (sliceSubspaceA_r3 ctx.ω.matrix) = 3)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftB g ∈ ctx.G) (hgr : g * gᴴ = 1)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁) (hvu : v ≠ u)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hEq : L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ)
    (hu : ∀ a b k p, W ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, W ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (hm₀ : m₀ ∈ S) : m₁ ∈ S := by
  by_contra hm₁
  obtain ⟨n,A,hAl,hAr,hLocal⟩ := hSplit.1 m₁ hm₁
  obtain ⟨j,c,n₀,n₁,φ₀,φ₁,ψ₀,ψ₁,hj,_,hn,hφ₀,hφ₁,hψ₀,hψ₁,_,hg₀,hg₁,hj₀,hj₁⟩ :=
    hSplit.2 m₀ hm₀
  have hSat : ∀ b d, g (b,n) (d,m₀) = 0 :=
    fun b d => (r3_3B2_g_row_sat g hgr S hSplit).1 m₁ hm₁ n A hAr hLocal b d m₀ hm
  have hColor : ∀ b k d, b ≠ c → g (b,k) (d,m₀) = 0 := by
    intro b k d hb
    fin_cases d
    · simp [hg₀,hb]
    · simp [hg₁,hb]
  let V := localLiftB g * W
  let F (K₀ K₁ : Matrix Qubit Path ℂ) (k : Qubit × B) : Matrix Qubit Path ℂ :=
    fun b p => ∑ d, (g (b,k) (d,m₀) * K₀ d p + g (b,k) (d,m₁) * K₁ d p)
  have transport (t : Qubit × B) (e : Qubit) (K₀ K₁ : Matrix Qubit Path ℂ)
      (h : ∀ a b k p, W ((a,b),k) (p,t) = if k = m₀ then U a e * K₀ b p
        else if k = m₁ then U a e * K₁ b p else 0) :
      ∀ a b k p, V ((a,b),k) (p,t) = U a e * F K₀ K₁ k b p := by
    intro a b k p
    change (localLiftB g * W) ((a,b),k) (p,t) = _
    rw [siteB_product_entry]
    simp only [F, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d _ => ?_
    rw [← Finset.sum_subset (Finset.subset_univ ({m₀,m₁} : Finset (Qubit × B)))]
    · rw [Finset.sum_insert (by simp [hm]), Finset.sum_singleton]
      simp only [h,if_true,if_neg hm.symm]
      ring
    · intro m _ hm'
      have he : m ≠ m₀ ∧ m ≠ m₁ := by simpa using hm'
      simp [h,he.1,he.2]
  let F₀ := F L₀ L₁
  let F₁ := F (J * L₀) (-(J * L₁))
  have hVu := transport u 0 L₀ L₁ hu
  have hVv := transport v 1 (J * L₀) (-(J * L₁))
    (by simpa only [Matrix.neg_apply,mul_neg] using hv)
  have hFwd : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 := by
    let K (P₀ P₁ : Matrix Qubit Path ℂ) (k : Qubit × B) :=
      if k = m₀ then P₀ else if k = m₁ then P₁ else 0
    apply r3_3B3_siteB_offdiag_zero_of_orthogonal_A ctx H hH hDiag hNe hKern
      g W hg hW u v hvu.symm U hU 0 (K L₀ L₁) (K (J * L₀) (-(J * L₁)))
    · intro a b k p
      rw [hu]
      by_cases h₀ : k = m₀
      · simp only [K,if_pos h₀]
      · by_cases h₁ : k = m₁
        · simp only [K,if_neg h₀,if_pos h₁]
        · simp only [K,if_neg h₀,if_neg h₁,Matrix.zero_apply,mul_zero]
    · intro a b k p
      change W ((a,b),k) (p,v) = U a 1 * K (J * L₀) (-(J * L₁)) k b p
      rw [hv]
      by_cases h₀ : k = m₀
      · simp only [K,if_pos h₀]
      · by_cases h₁ : k = m₁
        · simp only [K,if_neg h₀,if_pos h₁,Matrix.neg_apply,mul_neg]
        · simp only [K,if_neg h₀,if_neg h₁,Matrix.zero_apply,mul_zero]
  have hAt (P₀ P₁ : Matrix Qubit Path ℂ) : F P₀ P₁ n = A * P₁ := by
    ext b p
    simp [F,hSat,hLocal,Matrix.mul_apply]
  let b₀ : Qubit := 1-c
  have hb₀ : b₀ ≠ c := by dsimp [b₀]; fin_cases c <;> decide
  have hAway (k : Qubit × B) (hk : k ≠ n) (p : Path) : F₀ k b₀ p = 0 := by
    simp [F₀,F,hColor b₀ k _ hb₀,hLocal,hk]
  have hnz (d : Qubit) : ∃ a, U a d ≠ 0 := by
    by_contra! h
    have he := congrFun (congrFun hU d) d
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,h] at he
  obtain ⟨a,ha⟩ := hnz 0
  obtain ⟨a',ha'⟩ := hnz 1
  rw [forward_readout] at hFwd
  let f (k : Qubit × B) := columnBlock V k u * ctx.ω.matrix * (columnBlock V k v)ᴴ
  change (∑ k, f k) = 0 at hFwd
  have eval (k : Qubit × B) (b' : Qubit) :
      f k (a,b₀) (a',b') =
        (U a 0 * star (U a' 1)) * (F₀ k * ctx.ω.matrix * (F₁ k)ᴴ) b₀ b' := by
    have hL : columnBlock V k u = Matrix.of (fun p q : Path => U p.1 0 * F₀ k p.2 q) := by
      ext ⟨i,j⟩ p
      exact hVu i j k p
    have hR : columnBlock V k v = Matrix.of (fun p q : Path => U p.1 1 * F₁ k p.2 q) := by
      ext ⟨i,j⟩ p
      exact hVv i j k p
    change (columnBlock V k u * ctx.ω.matrix * (columnBlock V k v)ᴴ) (a,b₀) (a',b') = _
    rw [hL,hR]
    rw [fixed_A_cross_term ctx.ω.matrix (fun i => U i 0) (fun i => U i 1)
      (F₀ k) (F₁ k) a b₀ a' b']
    ring
  have hRow (b' : Qubit) : (F₀ n * ctx.ω.matrix * (F₁ n)ᴴ) b₀ b' = 0 := by
    have he := congrFun (congrFun hFwd (a,b₀)) (a',b')
    simp only [Matrix.sum_apply, Matrix.zero_apply] at he
    rw [Finset.sum_eq_single n] at he
    · rw [eval] at he
      exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero ha (star_ne_zero.mpr ha'))
    · intro k _ hk
      rw [eval]
      simp [Matrix.mul_apply,hAway k hk]
    · simp
  let R := L₁ * ctx.ω.matrix * L₁ᴴ
  let P := A * R * Jᴴ * Aᴴ
  have hP : ∀ b', P b₀ b' = 0 := by
    intro b'
    have he := hRow b'
    simp only [F₀,F₁,hAt, Matrix.mul_neg, Matrix.conjTranspose_neg, Matrix.conjTranspose_mul,
      Matrix.neg_apply, Matrix.mul_assoc, neg_eq_zero] at he
    simpa only [P,R,Matrix.mul_assoc] using he
  have hPd : P.det ≠ 0 := by
    obtain ⟨h₀,h₁,h₀₁,hL⟩ := pair_leg_coisometries L₀ L₁ hComp
    have hR : R.det ≠ 0 := by
      change (L₁ * ctx.ω.matrix * L₁ᴴ).det ≠ 0
      rw [← hEq, Matrix.det_fin_two]
      exact (r3_3B3_eq_omega_det_B_and_off_ne_zero ctx.ω.matrix ctx.ω.positive ctx.ω.trace_one
        hr3 hEqA hEqB L₀ L₁ h₀ h₁ h₀₁ hL hEq).1
    have un (Q : CMatrix Qubit Qubit) (hQ : Qᴴ * Q = 1) : Qᴴ.det ≠ 0 ∧ Q.det ≠ 0 := by
      have h := congrArg Matrix.det hQ
      rw [Matrix.det_mul, Matrix.det_one] at h
      constructor
      · intro hz
        simp [hz] at h
      · intro hz
        simp [hz] at h
    simp only [P, Matrix.det_mul]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (un A hAl).2 hR) (un J hJ).1) (un A hAl).1
  apply hPd
  rw [Matrix.det_fin_two]
  have hb : b₀ = 0 ∨ b₀ = 1 := by dsimp [b₀]; fin_cases c <;> decide
  rcases hb with h | h <;> rw [h] at hP <;> simp [hP]

open private pairRayEmbedding_isometry swap_matter_readout from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond
open private t4_fixed_B_column siteA_mul_fixed_B from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Close

private theorem orthogonal_ray_embeddings
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) :
    (pairRayEmbedding U 0)ᴴ * pairRayEmbedding U 1 = 0 := by
  ext b₀ b₁
  have ht : (∑ a : Qubit, star (U a 0) * U a 1) = 0 := by
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply]
      using congrFun (congrFun hU 0) 1
  rw [Matrix.mul_apply, Fintype.sum_prod_type (α₁ := Qubit) (α₂ := Qubit)]
  by_cases hb : b₀ = b₁
  · subst b₁
    simpa [pairRayEmbedding, Matrix.conjTranspose_apply] using ht
  · simp [pairRayEmbedding, Matrix.conjTranspose_apply, Ne.symm hb]

/-- The common strict coefficient cannot lie in the two orthogonal
spectator ranges of incident columns. The edges may have different
partners and need not lie in the same component. -/
theorem r3_3B3_forward_pinch_of_orthogonal_incident_A (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hVG : V ∈ ctx.G)
    (u₀ u₁ v₀ v₁ : Qubit × B) (he₀ : H v₀ u₀ ≠ 0) (he₁ : H v₁ u₁ ≠ 0)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (F₀ F₁ : (Qubit × B) → Matrix Qubit Path ℂ)
    (h₀ : ∀ a b k p, V ((a,b),k) (p,u₀) = U a 0 * F₀ k b p)
    (h₁ : ∀ a b k p, V ((a,b),k) (p,u₁) = U a 1 * F₁ k b p) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let E₀ := pairRayEmbedding U 0
  let E₁ := pairRayEmbedding U 1
  let P := E₀ * E₀ᴴ
  have hPB₀ (k : Qubit × B) : P * columnBlock V k u₀ = columnBlock V k u₀ := by
    have hB : columnBlock V k u₀ = E₀ * F₀ k := by
      ext ⟨a,b⟩ p
      exact (h₀ a b k p).trans (pairRayEmbedding_mul U 0 (F₀ k) a b p).symm
    rw [hB]
    simp [P,E₀,Matrix.mul_assoc,← Matrix.mul_assoc (pairRayEmbedding U 0)ᴴ,
      pairRayEmbedding_isometry U 0 hU]
  have hPB₁ (k : Qubit × B) : P * columnBlock V k u₁ = 0 := by
    have hB : columnBlock V k u₁ = E₁ * F₁ k := by
      ext ⟨a,b⟩ p
      exact (h₁ a b k p).trans (pairRayEmbedding_mul U 1 (F₁ k) a b p).symm
    rw [hB]
    simp [P,E₀,E₁,Matrix.mul_assoc,← Matrix.mul_assoc (pairRayEmbedding U 0)ᴴ,
      orthogonal_ray_embeddings U hU]
  let R (i j : Qubit × B) :=
    partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ)
  have hp₀ : P * R u₀ v₀ = R u₀ v₀ := by
    dsimp only [R]
    rw [forward_readout, Matrix.mul_sum]
    simp only [← Matrix.mul_assoc,hPB₀]
  have hp₁ : P * R u₁ v₁ = 0 := by
    dsimp only [R]
    rw [forward_readout, Matrix.mul_sum]
    simp only [← Matrix.mul_assoc,hPB₁,Matrix.zero_mul,Finset.sum_const_zero]
  obtain ⟨C,_,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern V hVG
  have hn₀ : u₀ ≠ v₀ := fun h => he₀ (by simpa [← h] using hDiag u₀)
  have hn₁ : u₁ ≠ v₁ := fun h => he₁ (by simpa [← h] using hDiag u₁)
  change ∀ i j, i ≠ j → R i j = H j i • C at hOff
  rw [hOff u₀ v₀ hn₀, Matrix.mul_smul] at hp₀
  rw [hOff u₁ v₁ hn₁, Matrix.mul_smul] at hp₁
  have hZero : P * C = 0 := (smul_eq_zero.mp hp₁).resolve_left he₁
  rw [hZero, smul_zero] at hp₀
  have hC : C = 0 := (smul_eq_zero.mp hp₀.symm).resolve_left he₀
  intro i j hij
  change R i j = 0
  rw [hOff i j hij, hC, smul_zero]

private theorem forward_pinch_of_orthogonal_incident_B (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hVG : V ∈ ctx.G)
    (u₀ u₁ v₀ v₁ : Qubit × B) (he₀ : H v₀ u₀ ≠ 0) (he₁ : H v₁ u₁ ≠ 0)
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (F₀ F₁ : (Qubit × B) → Matrix Qubit Path ℂ)
    (h₀ : ∀ a b k p, V ((a,b),k) (p,u₀) = F₀ k a p * U b 0)
    (h₁ : ∀ a b k p, V ((a,b),k) (p,u₁) = F₁ k a p * U b 1) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  have hAdm : swapWholeMatrix V ∈ ctx.swap.G := by
    change swapWholeMatrix (swapWholeMatrix V) ∈ ctx.G
    rwa [swapWholeMatrix_involutive]
  let K (F : (Qubit × B) → Matrix Qubit Path ℂ) (k : Qubit × B) : Matrix Qubit Path ℂ :=
    fun a p => F k a (p.2,p.1)
  have h := r3_3B3_forward_pinch_of_orthogonal_incident_A ctx.swap H hH hDiag hNe
    (fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X))
    (swapWholeMatrix V) hAdm u₀ u₁ v₀ v₁ he₀ he₁ U hU (K F₀) (K F₁)
    (fun a b k ⟨p,q⟩ => (h₀ b a k (q,p)).trans (mul_comm _ _))
    (fun a b k ⟨p,q⟩ => (h₁ b a k (q,p)).trans (mul_comm _ _))
  intro i j hij
  have he := h i j hij
  rw [swap_matter_readout] at he
  simpa only [swapPathMatrix_involutive, show swapPathMatrix (0 : CMatrix Path Path) = 0 from rfl]
    using congrArg swapPathMatrix he

/-- A four-label tile forces forward pinching after any admitted A
append when both columns in one spectator frame are phase-incident. -/
theorem r3_3B3_siteA_forward_pinch_of_T4_frame_edges (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (m Q : Path → Qubit × B) (hm : Function.Injective m)
    (U : CMatrix Qubit Qubit) (F : Qubit → CMatrix Qubit Qubit)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a,b),m p) (r,Q q) = U a q.1 * F q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Qubit × B), (∀ p, k ≠ m p) → ∀ a b r,
      localCircuit w ((a,b),k) (r,Q q) = 0)
    (e : Qubit) (hF : (F e)ᴴ * F e = 1)
    (v₀ v₁ : Qubit × B) (he₀ : H v₀ (Q (e,0)) ≠ 0) (he₁ : H v₁ (Q (e,1)) ≠ 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  let W := localCircuit w
  let V := localLiftA g * W
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ (localCircuit_mem_G_of_3B3 ctx w hMem)
  have fixed (d : Qubit) : ∃ L : (Qubit × B) → Matrix Qubit Path ℂ,
      ∀ a b k p, V ((a,b),k) (p,Q (e,d)) = L k a p * F e b d := by
    obtain ⟨L,hL⟩ := t4_fixed_B_column w m Q hm U F Ψ φ hIn hOut (e,d)
    exact siteA_mul_fixed_B g W (Q (e,d)) (fun b => F e b d) L hL
  obtain ⟨L₀,hL₀⟩ := fixed 0
  obtain ⟨L₁,hL₁⟩ := fixed 1
  exact forward_pinch_of_orthogonal_incident_B ctx H hH hDiag hNe hKern V hVG
    _ _ v₀ v₁ he₀ he₁ (F e) hF L₀ L₁ hL₀ hL₁

omit [Nonempty B] in
private theorem component_incident
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (c₀ : GraphComp H hH) (hCard : 1 < (compSet H hH c₀).card)
    (x : Qubit × B) (hx : x ∈ compSet H hH c₀) : ∃ y, H y x ≠ 0 := by
  have hh : ∃ y ≠ x, y ∈ compSet H hH c₀ := by
    obtain ⟨a,ha,b,hb,hab⟩ := Finset.one_lt_card.mp hCard
    by_cases he : a = x
    · exact ⟨b, by simpa only [he] using hab.symm, hb⟩
    · exact ⟨a,he,ha⟩
  obtain ⟨y,hy,hyc⟩ := hh
  have hr := (compOf_eq_iff H hH y x).mp
    ((Finset.mem_filter.mp hyc).2.trans (Finset.mem_filter.mp hx).2.symm)
  cases hr with
  | refl => exact (hy rfl).elim
  | tail _ h => exact ⟨_, h.2⟩

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem tile_contains_frame_pair (Q : Path → Qubit × B) (hQ : Function.Injective Q)
    (s : Finset (Qubit × B)) (hCard : 3 ≤ s.card)
    (hCover : ∀ t ∈ s, ∃ q, t = Q q) : ∃ e, Q (e,0) ∈ s ∧ Q (e,1) ∈ s := by
  let p : Finset Path := Finset.univ.filter (fun q => Q q ∈ s)
  have he : p.image Q = s := by
    ext t
    constructor
    · intro ht
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp ht
      exact (Finset.mem_filter.mp hq).2
    · intro ht
      obtain ⟨q,rfl⟩ := hCover t ht
      exact Finset.mem_image.mpr ⟨q,Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩,rfl⟩
  have hp : 3 ≤ p.card := by
    rw [← he, Finset.card_image_of_injective _ hQ] at hCard
    exact hCard
  by_contra! h
  have hinj : Set.InjOn (Prod.fst : Path → Qubit) ↑p := by
    rintro ⟨a,b⟩ hx ⟨c,d⟩ hy hac
    change a = c at hac
    subst c
    have hb := (Finset.mem_filter.mp (show (a,b) ∈ p from hx)).2
    have hd := (Finset.mem_filter.mp (show (a,d) ∈ p from hy)).2
    fin_cases b <;> fin_cases d
    · rfl
    · exact (h a hb hd).elim
    · exact (h a hd hb).elim
    · rfl
  have h2 := (p.image (Prod.fst : Path → Qubit)).card_le_univ
  rw [Finset.card_image_of_injOn hinj] at h2
  have hTwo : Fintype.card FixedMediatorWords.Qubit = 2 := by decide
  rw [hTwo] at h2
  omega

/-- Forward pinching holds when a phase component of size at least three
is carried by one old Type 4A tile. The component forces both columns
of a common spectator frame to be incident, even if their edges differ. -/
theorem r3_3B3_siteA_forward_pinch_of_T4_component (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G)
    (m Q : Path → Qubit × B) (hm : Function.Injective m) (hQ : Function.Injective Q)
    (hCover : ∀ t ∈ compSet H hH c₀, ∃ q, t = Q q)
    (U : CMatrix Qubit Qubit) (F : Qubit → CMatrix Qubit Qubit)
    (hF : ∀ e, (F e)ᴴ * F e = 1)
    (Ψ : CMatrix Path Path) (φ : Path → Path → ℂ)
    (hIn : ∀ q p : Path, ∀ a b : Qubit, ∀ r : Path,
      localCircuit w ((a,b),m p) (r,Q q) = U a q.1 * F q.1 b q.2 * φ q p * Ψ p r)
    (hOut : ∀ (q : Path) (k : Qubit × B), (∀ p, k ≠ m p) → ∀ a b r,
      localCircuit w ((a,b),k) (r,Q q) = 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0 := by
  obtain ⟨e,h₀,h₁⟩ := tile_contains_frame_pair Q hQ _ hCard hCover
  obtain ⟨v₀,hv₀⟩ := component_incident H hH c₀ (by omega) _ h₀
  obtain ⟨v₁,hv₁⟩ := component_incident H hH c₀ (by omega) _ h₁
  exact r3_3B3_siteA_forward_pinch_of_T4_frame_edges ctx H hH hDiag hNe hKern w hMem
    g hg m Q hm U F Ψ φ hIn hOut e (hF e) v₀ v₁ hv₀ hv₁

private theorem finrank_of_equatorial_slice (ω : CMatrix Path Path)
    (h : ∀ Y : CMatrix Qubit Qubit,
      Y ∈ sliceSubspaceA_r3 ω ↔ Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0) :
    Module.finrank ℂ (sliceSubspaceA_r3 ω) = 3 := by
  let f : CMatrix Qubit Qubit →ₗ[ℂ] ℂ :=
    { toFun := fun Y => Y 0 0 - Y 1 1
      map_add' := fun X Y => by simp only [Matrix.add_apply]; ring
      map_smul' := fun a X => by simp only [Matrix.smul_apply,smul_eq_mul,RingHom.id_apply]; ring }
  have hk : sliceSubspaceA_r3 ω = LinearMap.ker f := by
    ext Y
    rw [h Y, LinearMap.mem_ker]
    simp [f, sub_eq_add_neg]
  have hf : Function.Surjective f := by
    intro z
    exact ⟨Matrix.single 0 0 z, by simp [f]⟩
  have hr := f.finrank_range_add_finrank_ker
  rw [← hk, LinearMap.range_eq_top.mpr hf, finrank_top, Module.finrank_self] at hr
  have h₄ : Module.finrank ℂ (CMatrix Qubit Qubit) = 4 := by
    change Module.finrank ℂ (Matrix Qubit Qubit ℂ) = 4
    rw [Module.finrank_matrix, Module.finrank_self]
    decide
  omega

/-- Under the full equatorial slice law an A splitter cannot split only
one leg of a paired-B column. The two labels here are the actual
nonzero mediator support of the column. -/
theorem r3_3B3_pairFixedB_siteA_split_synchronous (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceB : ∀ Y : CMatrix Qubit Qubit,
      Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔ Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u k₀ k₁ : Qubit × B) (hk : k₀ ≠ k₁) (hPair : Is3B3PairFixedB ctx w u)
    (hHit₀ : columnBlock (localCircuit w) k₀ u ≠ 0)
    (hHit₁ : columnBlock (localCircuit w) k₁ u ≠ 0) :
    k₀ ∈ S ↔ k₁ ∈ S := by
  let W := localCircuit (w.map LocalLetter.swap)
  have hWG : W ∈ ctx.swap.G := by
    change swapWholeMatrix W ∈ ctx.G
    rw [show W = swapWholeMatrix (localCircuit w) from (localCircuit_swap w).symm,
      swapWholeMatrix_involutive]
    exact localCircuit_mem_G_of_3B3 ctx w hMem
  have hBg : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  have hGr := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hs (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hEqA' : ∀ b b' : Qubit, ctx.swap.ω.matrix (0,b) (0,b') = ctx.swap.ω.matrix (1,b) (1,b') :=
    hEqB
  have hEqB' : ∀ a a' : Qubit, ctx.swap.ω.matrix (a,0) (a',0) = ctx.swap.ω.matrix (a,1) (a',1) :=
    hEqA
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩ := hPair
  have hit (k : Qubit × B) (hh : columnBlock (localCircuit w) k u ≠ 0) : k = m₀ ∨ k = m₁ := by
    by_contra! hn
    apply hh
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ ⟨p,q⟩
    have he := hu b a k (q,p)
    rw [← localCircuit_swap] at he
    simpa only [if_neg hn.1, if_neg hn.2] using he
  have hr := finrank_of_equatorial_slice ctx.swap.ω.matrix hSliceB
  have h01 := r3_3B3_pairFixedA_siteB_second_leg_split ctx.swap H hH hDiag hNe hs hr
    hEqA' hEqB' W hWG g hBg hGr S hSplit u v m₀ m₁ hm hvu U J hU hJ L₀ L₁ hComp hEq hu hv
  have hJ' : (-J)ᴴ * (-J) = 1 := by simp [hJ]
  have hu' (a b : Qubit) (k : Qubit × B) (p : Path) :
      W ((a,b),k) (p,u) = if k = m₁ then U a 0 * L₁ b p
        else if k = m₀ then U a 0 * L₀ b p else 0 := by
    rw [show W = localCircuit (w.map LocalLetter.swap) from rfl, hu]
    by_cases h₀ : k = m₀
    · subst k; simp [hm]
    · simp [h₀]
  have hv' (a b : Qubit) (k : Qubit × B) (p : Path) :
      W ((a,b),k) (p,v) = if k = m₁ then U a 1 * ((-J) * L₁) b p
        else if k = m₀ then -(U a 1 * ((-J) * L₀) b p) else 0 := by
    rw [show W = localCircuit (w.map LocalLetter.swap) from rfl, hv]
    by_cases h₀ : k = m₀
    · subst k; simp [hm]
    · simp [h₀]
  have h10 := r3_3B3_pairFixedA_siteB_second_leg_split ctx.swap H hH hDiag hNe hs hr
    hEqA' hEqB' W hWG g hBg hGr S hSplit u v m₁ m₀ hm.symm hvu U (-J) hU hJ'
    L₁ L₀ (by simpa only [add_comm] using hComp) hEq.symm hu' hv'
  rcases hit k₀ hHit₀ with hx | hx <;> rcases hit k₁ hHit₁ with hy | hy
  · exact (hk (hx.trans hy.symm)).elim
  · rw [hx,hy]; exact ⟨h01,h10⟩
  · rw [hx,hy]; exact ⟨h10,h01⟩
  · exact (hk (hx.trans hy.symm)).elim

private def RowSelector {M : Type*} (W : CMatrix (Whole M) (Whole M)) (m : M) : Prop :=
  ∃ P : CMatrix Path Path, P.IsHermitian ∧
    (∀ t, columnBlock W m t * P = columnBlock W m t) ∧
    ∀ k ≠ m, ∀ t, columnBlock W m t = 0 ∨ columnBlock W k t * P = 0

omit [Nonempty B] in
private theorem rowSelector_type1
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hWr : W * Wᴴ = 1)
    (m u : Qubit × B) (U : CMatrix Path Path) (hU : U * Uᴴ = 1)
    (hCol : ∀ p q k, W (p,k) (q,u) = if k = m then U p q else 0) :
    RowSelector W m := by
  refine ⟨1, Matrix.isHermitian_one, fun t => Matrix.mul_one _, fun k hk t => ?_⟩
  by_cases ht : t = u
  · subst t
    exact Or.inr (by
      rw [Matrix.mul_one]
      exact columnBlock_eq_zero_of_entries fun p q => by simp [hCol,hk])
  · exact Or.inl (columnBlock_eq_zero_of_entries fun p q =>
      r3_3B3_T1_row_sat W hWr u m U hU hCol p q t ht)

private theorem rowSelector_pairA (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u m : Qubit × B)
    (hA : Is3B3PairFixedA ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0) :
    RowSelector (localCircuit w) m := by
  obtain ⟨m₀,m₁,v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := hA
  let W := localCircuit w
  have hReach : m = m₀ ∨ m = m₁ := by
    by_contra! hz
    obtain ⟨a,b,p,h⟩ := hTouch
    exact h (by simp [hu,hz.1,hz.2])
  obtain ⟨hL₀,hL₁,hOrth,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hRev : L₁ * L₀ᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose hOrth
  have select (j n : Qubit × B) (L K : Matrix Qubit Path ℂ)
      (hL : L * Lᴴ = 1) (hKL : K * Lᴴ = 0) (s r : ℂ) (hs : s * star s = 1)
      (hju : ∀ a b p, W ((a,b),j) (p,u) = U a 0 * L b p)
      (hjv : ∀ a b p, W ((a,b),j) (p,v) = s * (U a 1 * (J * L) b p))
      (hnu : ∀ a b p, W ((a,b),n) (p,u) = U a 0 * K b p)
      (hnv : ∀ a b p, W ((a,b),n) (p,v) = r * (U a 1 * (J * K) b p))
      (hOutside : ∀ k, k ≠ j → k ≠ n → ∀ a b p,
        W ((a,b),k) (p,u) = 0 ∧ W ((a,b),k) (p,v) = 0) :
      RowSelector W j := by
    let P := Lᴴ * L
    have hL' : L * P = L := by simp [P, ← Matrix.mul_assoc, hL]
    have hK' : K * P = 0 := by simp [P, ← Matrix.mul_assoc, hKL]
    have hZero (t : Qubit × B) (htu : t ≠ u) (htv : t ≠ v) : columnBlock W j t = 0 :=
      columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => r3_3B3_T2A_row_sat W hWr u v j hvu
        U J (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ) L hL s hs hju hjv a b p t htu htv
    have form (i : Qubit × B) (D : Matrix Qubit Path ℂ) (z : ℂ)
        (hiu : ∀ a b p, W ((a,b),i) (p,u) = U a 0 * D b p)
        (hiv : ∀ a b p, W ((a,b),i) (p,v) = z * (U a 1 * (J * D) b p)) :
        columnBlock W i u = pairRayEmbedding U 0 * D ∧
          columnBlock W i v = (z • (pairRayEmbedding U 1 * J)) * D := by
      constructor
      · ext ⟨a,b⟩ p
        exact (hiu a b p).trans (pairRayEmbedding_mul U 0 D a b p).symm
      · rw [Matrix.smul_mul, Matrix.mul_assoc]
        ext ⟨a,b⟩ p
        simpa only [columnBlock,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,pairRayEmbedding_mul]
          using hiv a b p
    obtain ⟨hju',hjv'⟩ := form j L s hju hjv
    obtain ⟨hnu',hnv'⟩ := form n K r hnu hnv
    refine ⟨P, Matrix.isHermitian_conjTranspose_mul_self L, ?_, ?_⟩
    · intro t
      by_cases htu : t = u
      · subst t
        rw [hju',Matrix.mul_assoc,hL']
      · by_cases htv : t = v
        · subst t
          rw [hjv',Matrix.mul_assoc,hL']
        · rw [hZero t htu htv, Matrix.zero_mul]
    · intro k hkj t
      have hU' : columnBlock W k u * P = 0 := by
        by_cases hkn : k = n
        · subst k
          rw [hnu',Matrix.mul_assoc,hK',Matrix.mul_zero]
        · rw [columnBlock_eq_zero_of_entries (fun ⟨a,b⟩ p => (hOutside k hkj hkn a b p).1),
            Matrix.zero_mul]
      have hV' : columnBlock W k v * P = 0 := by
        by_cases hkn : k = n
        · subst k
          rw [hnv',Matrix.mul_assoc,hK',Matrix.mul_zero]
        · rw [columnBlock_eq_zero_of_entries (fun ⟨a,b⟩ p => (hOutside k hkj hkn a b p).2),
            Matrix.zero_mul]
      by_cases htu : t = u
      · subst t
        exact Or.inr hU'
      · by_cases htv : t = v
        · subst t
          exact Or.inr hV'
        · exact Or.inl (hZero t htu htv)
  rcases hReach with h | h
  · subst m
    exact select m₀ m₁ L₀ L₁ hL₀ hRev 1 (-1) (by simp) (fun a b p => by simp [W,hu])
      (fun a b p => by simp [W,hv]) (fun a b p => by simp [W,hu,hm.symm])
      (fun a b p => by simp [W,hv,hm.symm]) (fun k hk hkn a b p => by simp [W,hu,hv,hk,hkn])
  · subst m
    exact select m₁ m₀ L₁ L₀ hL₁ hOrth (-1) 1 (by simp) (fun a b p => by simp [W,hu,hm.symm])
      (fun a b p => by simp [W,hv,hm.symm]) (fun a b p => by simp [W,hu])
      (fun a b p => by simp [W,hv]) (fun k hk hkn a b p => by simp [W,hu,hv,hk,hkn])

omit [DecidableEq B] [Nonempty B] in
private theorem columnBlock_product
    (G W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (k t : Qubit × B) :
    columnBlock (G * W) k t = ∑ m, columnBlock G k m * columnBlock W m t := by
  ext p q
  simp only [columnBlock,Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]

private theorem adjoint_local_output_pinch
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (m n j : Qubit × B) (hm : m ∉ S) (hn : n ≠ j) (hEdge : H j n ≠ 0)
    (D : CMatrix Qubit Qubit) (hDr : D * Dᴴ = 1)
    (hD : ∀ a k d, g (a,k) (d,m) = if k = n then D a d else 0)
    (hSelector : RowSelector W m) :
    let V := localLiftA g * W
    ∀ i k : Qubit × B, i ≠ k →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i k 1) * V) = 0 := by
  let G := localLiftA g
  let V := G * W
  have hVg := ctx.hG_mul _ hg _ hW
  have hGr : g * gᴴ = 1 := mul_eq_one_comm.mp (localLiftA_unitary_left g (ctx.hG_unit _ hg).1)
  have hSat := (r3_3B2_g_row_sat g hGr S hSplit).1 m hm n D hDr hD
  obtain ⟨P,hP,hLeft,hOther⟩ := hSelector
  have hN (t : Qubit × B) : columnBlock V n t = columnBlock G n m * columnBlock W m t := by
    change columnBlock (G * W) n t = _
    rw [columnBlock_product, Finset.sum_eq_single m]
    · intro k _ hk
      have hz : columnBlock G n k = 0 := columnBlock_eq_zero_of_entries fun ⟨a,b⟩ ⟨d,e⟩ =>
        by simp [G, localLiftA_apply, hSat a d k hk]
      rw [hz, Matrix.zero_mul]
    · simp
  have hB (t : Qubit × B) :
      columnBlock V n t = 0 ∨ columnBlock V j t * P = 0 := by
    by_cases ht : columnBlock W m t = 0
    · exact Or.inl (by rw [hN,ht,Matrix.mul_zero])
    · right
      change columnBlock (G * W) j t * P = 0
      rw [columnBlock_product, Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = m
      · subst k
        have hz : columnBlock G j m = 0 :=
          columnBlock_eq_zero_of_entries fun ⟨a,b⟩ ⟨d,e⟩ => by simp [G,localLiftA_apply,hD,hn.symm]
        rw [hz,Matrix.zero_mul,Matrix.zero_mul]
      · rw [Matrix.mul_assoc,(hOther k hk t).resolve_left ht,Matrix.mul_zero]
  have hL (t : Qubit × B) : P * (columnBlock V n t)ᴴ = (columnBlock V n t)ᴴ := by
    have he : columnBlock V n t * P = columnBlock V n t := by
      rw [hN,Matrix.mul_assoc,hLeft]
    simpa only [Matrix.conjTranspose_mul,hP.eq] using congrArg Matrix.conjTranspose he
  have hz := r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern
    Vᴴ (ctx.hG_adj _ hVg) n j hn P hP
  have hCross : partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single n j 1) * Vᴴᴴ) = 0 := by
    apply hz
    · rw [adjoint_readout,Matrix.mul_sum]
      simp only [← Matrix.mul_assoc,hL]
    · rw [adjoint_readout,Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro t _
      rcases hB t with hb | hb
      · simp [hb]
      · rw [Matrix.mul_assoc,hb,Matrix.mul_zero]
  obtain ⟨C,_,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern Vᴴ (ctx.hG_adj _ hVg)
  rw [hOff n j hn] at hCross
  have hC : C = 0 := (smul_eq_zero.mp hCross).resolve_left hEdge
  change ∀ i k : Qubit × B, i ≠ k →
    partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i k 1) * V) = 0
  intro i k hik
  simpa only [hC,smul_zero,Matrix.conjTranspose_conjTranspose] using hOff i k hik

/-- A phase-incident local output inherited from a paired-A row forces
the entire adjoint comparison of the appended word to pinch. Other
outputs of the same letter may split. -/
theorem r3_3B3_siteA_adjoint_pinch_of_local_pair_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u m n j : Qubit × B) (hm : m ∉ S) (hn : n ≠ j) (hEdge : H j n ≠ 0)
    (hPair : Is3B3PairFixedA ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),m) (p,u) ≠ 0)
    (D : CMatrix Qubit Qubit) (hDr : D * Dᴴ = 1)
    (hD : ∀ a k d, g (a,k) (d,m) = if k = n then D a d else 0) :
    let V := localLiftA g * localCircuit w
    ∀ i k : Qubit × B, i ≠ k →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i k 1) * V) = 0 := by
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  exact adjoint_local_output_pinch ctx H hH hDiag hNe hKern _ hW g hg S hSplit
    m n j hm hn hEdge D hDr hD (rowSelector_pairA ctx w (ctx.hG_unit _ hW).2 u m hPair hTouch)

private theorem rowSelector_t4A (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1) (u k : Qubit × B)
    (hT4 : Is3B3T4AGen ctx w u)
    (hTouch : ∃ a b p, localCircuit w ((a,b),k) (p,u) ≠ 0) :
    RowSelector (localCircuit w) k := by
  obtain ⟨m,Q,U,F,Ψ,φ,_,hQ,hQu,_,hU,hF,_,hΨ,hφ,_,_,hIn,hOut⟩ := hT4
  let W := localCircuit w
  obtain ⟨p,hp⟩ : ∃ p, k = m p := by
    by_contra! hn
    obtain ⟨a,b,r,hr⟩ := hTouch
    exact hr (hQu ▸ hOut (0,0) k hn a b r)
  subst k
  let E : CMatrix Path Path := Matrix.single p p 1
  let P : CMatrix Path Path := Ψᴴ * E * Ψ
  have hE : E.IsHermitian := by
    ext i j
    simp only [E, Matrix.conjTranspose_apply, Matrix.single_apply, apply_ite star,
      star_one, star_zero, and_comm]
  have hP : P.IsHermitian := Matrix.isHermitian_conjTranspose_mul_mul Ψ hE
  have mul_proj (s q : Path) :
      columnBlock W (m s) (Q q) * P = if s = p then columnBlock W (m s) (Q q) else 0 := by
    let A : CMatrix Path Path := fun ab j =>
      if j = s then U ab.1 q.1 * F q.1 ab.2 q.2 * φ q s else 0
    have hBlock : columnBlock W (m s) (Q q) = A * Ψ := by
      ext ⟨a,b⟩ r
      simpa [columnBlock, Matrix.mul_apply, A, W] using hIn q s a b r
    have hAE : A * E = if s = p then A else 0 := by
      ext i j
      rw [Matrix.mul_apply, Finset.sum_eq_single p]
      · by_cases hs : s = p
        · subst s
          by_cases hj : j = p
          · subst j
            simp [A,E]
          · simp [A,E,hj,Ne.symm hj]
        · simp [A,hs,Ne.symm hs]
      · intro j' _ hj'
        simp [E,Ne.symm hj']
      · simp
    rw [hBlock, show P = _ from rfl]
    calc
      (A * Ψ) * (Ψᴴ * E * Ψ) = (A * (Ψ * Ψᴴ) * E) * Ψ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hΨ, Matrix.mul_one, hAE]; split <;> simp
  have sat (t : Qubit × B) (ht : ∀ q, t ≠ Q q) : columnBlock W (m p) t = 0 :=
    t4_saturated_rows W hWr m Q hQ U F hU (fun a => (hF a).2) Ψ hΨ φ hφ hIn p t ht
  refine ⟨P,hP,?_,?_⟩
  · intro t
    by_cases ht : ∃ q, t = Q q
    · obtain ⟨q,rfl⟩ := ht
      simpa only [if_pos rfl] using mul_proj p q
    · push_neg at ht
      rw [sat t ht,Matrix.zero_mul]
  · intro k hk t
    by_cases ht : ∃ q, t = Q q
    · obtain ⟨q,rfl⟩ := ht
      right
      by_cases hh : ∃ s, k = m s
      · obtain ⟨s,rfl⟩ := hh
        have hs : s ≠ p := fun h => hk (congrArg m h)
        simpa only [if_neg hs] using mul_proj s q
      · push_neg at hh
        rw [columnBlock_eq_zero_of_entries (fun ⟨a,b⟩ r => hOut q k hh a b r), Matrix.zero_mul]
    · push_neg at ht
      exact Or.inl (sat t ht)

omit [Fintype B] [DecidableEq B] [Nonempty B] in
private theorem rowSelector_swap
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (m : Qubit × B)
    (h : RowSelector W m) : RowSelector (swapWholeMatrix W) m := by
  have hBlock (k t : Qubit × B) :
      columnBlock (swapWholeMatrix W) k t = swapPathMatrix (columnBlock W k t) := rfl
  have hMul (X Y : CMatrix Path Path) :
      swapPathMatrix (X * Y) = swapPathMatrix X * swapPathMatrix Y :=
    (Matrix.submatrix_mul_equiv X Y _ (Equiv.prodComm Qubit Qubit) _).symm
  have hAdj (X : CMatrix Path Path) : swapPathMatrix Xᴴ = (swapPathMatrix X)ᴴ := rfl
  have hZero : swapPathMatrix (0 : CMatrix Path Path) = 0 := rfl
  obtain ⟨P,hP,hL,hR⟩ := h
  refine ⟨swapPathMatrix P, ?_, ?_, ?_⟩
  · rw [Matrix.IsHermitian, ← hAdj, hP.eq]
  · intro t
    rw [hBlock, ← hMul, hL]
  · intro k hk t
    rcases hR k hk t with h | h
    · exact Or.inl (by rw [hBlock,h,hZero])
    · exact Or.inr (by rw [hBlock,← hMul,h,hZero])

private theorem pair_word_row_selectors (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hWr : localCircuit w * (localCircuit w)ᴴ = 1)
    (hPair : Is3B3PairWord ctx w) :
    ∀ m, RowSelector (localCircuit w) m := by
  intro m
  obtain ⟨u,a,b,p,hEntry⟩ : ∃ u a b p, localCircuit w ((a,b),m) (p,u) ≠ 0 := by
    by_contra! hz
    have h := congrFun (congrFun hWr ((0,0),m)) ((0,0),m)
    simp [Matrix.mul_apply,Matrix.conjTranspose_apply,hz] at h
  have hWr' : localCircuit (w.map LocalLetter.swap) * (localCircuit (w.map LocalLetter.swap))ᴴ = 1 := by
    rw [← localCircuit_swap, ← swapWholeMatrix_conjTranspose, ← swapWholeMatrix_mul, hWr, swapWholeMatrix_one]
  have hEntry' : ∃ a' b' p', localCircuit (w.map LocalLetter.swap) ((a',b'),m) (p',u) ≠ 0 :=
    ⟨b,a,(p.2,p.1),by simpa only [← localCircuit_swap] using hEntry⟩
  have unswap (hs : RowSelector (localCircuit (w.map LocalLetter.swap)) m) :
      RowSelector (localCircuit w) m := by
    simpa only [← localCircuit_swap,swapWholeMatrix_involutive] using
      rowSelector_swap _ m hs
  rcases hPair u with h | h | h | h | h
  · obtain ⟨n,U,_,hU,_,hCol⟩ := h
    have he : m = n := by
      by_contra hn
      exact hEntry (by simp [hCol,hn])
    subst m
    exact rowSelector_type1 _ hWr n u U hU hCol
  · exact rowSelector_pairA ctx w hWr u m h ⟨a,b,p,hEntry⟩
  · exact unswap (rowSelector_pairA ctx.swap _ hWr' u m h hEntry')
  · exact rowSelector_t4A ctx w hWr u m h ⟨a,b,p,hEntry⟩
  · exact unswap (rowSelector_t4A ctx.swap _ hWr' u m h hEntry')

/-- An appended A gate has zero adjoint coefficient if any of its local
outputs belongs to a nontrivial phase component. The prefix may have
all five paired column types and the letter may split elsewhere. -/
theorem r3_3B3_siteA_adjoint_pinch_of_local_output (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (m n j : Qubit × B) (hm : m ∉ S) (hn : n ≠ j) (hEdge : H j n ≠ 0)
    (D : CMatrix Qubit Qubit) (hDr : D * Dᴴ = 1)
    (hD : ∀ a k d, g (a,k) (d,m) = if k = n then D a d else 0) :
    let V := localLiftA g * localCircuit w
    ∀ i k : Qubit × B, i ≠ k →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i k 1) * V) = 0 := by
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  exact adjoint_local_output_pinch ctx H hH hDiag hNe hKern _ hW g hg S hSplit
    m n j hm hn hEdge D hDr hD (pair_word_row_selectors ctx w (ctx.hG_unit _ hW).2 hPair m)

private theorem isolated_pair_forces_adjoint_pinch (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hV : V ∈ ctx.G)
    (n₀ n₁ : Qubit × B) (hPhase : compOf H hH n₀ = c₀)
    (hFringe : ∀ i, (i = n₀ ∨ i = n₁) → ∀ j, j ≠ n₀ → j ≠ n₁ →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴᴴ) = 0) :
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0 := by
  obtain ⟨C,_,hOff,_⟩ := r3_inStrictB2L_offdiag_herm ctx H hH hDiag hNe hKern Vᴴ (ctx.hG_adj _ hV)
  have hC : C = 0 := by
    by_contra hC
    have hNoEdge (i j : Qubit × B) (hi : i = n₀ ∨ i = n₁) (h₀ : j ≠ n₀) (h₁ : j ≠ n₁) :
        ¬ graphAdj H i j := by
      intro hadj
      have he := hFringe i hi j h₀ h₁
      rw [hOff i j hadj.1] at he
      exact (graphAdj_symm H hH hadj).2 ((smul_eq_zero.mp he).resolve_right hC)
    have hReach (x : Qubit × B) (hr : graphReach H n₀ x) : x = n₀ ∨ x = n₁ := by
      induction hr with
      | refl => exact Or.inl rfl
      | @tail i j _ hadj ih =>
        by_contra! hj
        exact hNoEdge i j ih hj.1 hj.2 hadj
    have hSub : compSet H hH c₀ ⊆ ({n₀,n₁} : Finset (Qubit × B)) := by
      intro x hx
      have hr := (compOf_eq_iff H hH n₀ x).mp (hPhase.trans (Finset.mem_filter.mp hx).2.symm)
      simpa using hReach x hr
    have hLe := (Finset.card_le_card hSub).trans Finset.card_le_two
    omega
  intro i j hij
  simpa only [hC,smul_zero,Matrix.conjTranspose_conjTranspose] using hOff i j hij

omit [Nonempty B] in
private theorem merged_row_selector_products
    (G W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (m l n₀ n₁ : Qubit × B)
    (hm : m ≠ l) (hM : RowSelector W m) (hL : RowSelector W l)
    (hSame : ∀ t, columnBlock W m t = 0 ↔ columnBlock W l t = 0)
    (hIn : ∀ i, (i = n₀ ∨ i = n₁) → ∀ k, k ≠ m → k ≠ l → columnBlock G i k = 0)
    (hOut : ∀ j, j ≠ n₀ → j ≠ n₁ → columnBlock G j m = 0 ∧ columnBlock G j l = 0) :
    let V := G * W
    ∃ P : CMatrix Path Path, P.IsHermitian ∧
      (∀ i, (i = n₀ ∨ i = n₁) → ∀ t, columnBlock V i t * P = columnBlock V i t) ∧
      ∀ i, (i = n₀ ∨ i = n₁) → ∀ j, j ≠ n₀ → j ≠ n₁ → ∀ t,
        columnBlock V i t = 0 ∨ columnBlock V j t * P = 0 := by
  let V := G * W
  obtain ⟨P,hP,hPP,hOP⟩ := hM
  obtain ⟨Q,hQ,hQQ,hOQ⟩ := hL
  have hForm (i : Qubit × B) (hi : i = n₀ ∨ i = n₁) (t : Qubit × B) :
      columnBlock V i t =
        columnBlock G i m * columnBlock W m t + columnBlock G i l * columnBlock W l t := by
    change columnBlock (G * W) i t = _
    rw [columnBlock_product, ← Finset.sum_subset (Finset.subset_univ ({m,l} : Finset (Qubit × B)))]
    · rw [Finset.sum_insert (by simp [hm]), Finset.sum_singleton]
    · intro k _ hk
      have hz : k ≠ m ∧ k ≠ l := by simpa using hk
      rw [hIn i hi k hz.1 hz.2,Matrix.zero_mul]
  refine ⟨P+Q,hP.add hQ,?_,?_⟩
  · intro i hi t
    rw [hForm i hi t]
    by_cases ht : columnBlock W m t = 0
    · simp [ht,(hSame t).mp ht]
    · have he := (hSame t).not.mp ht
      simp only [Matrix.add_mul,Matrix.mul_add,Matrix.mul_assoc,
        hPP,hQQ,(hOP l hm.symm t).resolve_left ht,(hOQ m hm t).resolve_left he,
        Matrix.mul_zero,add_zero,zero_add]
  · intro i hi j hj₀ hj₁ t
    by_cases ht : columnBlock W m t = 0
    · exact Or.inl (by rw [hForm i hi t, ht, (hSame t).mp ht]; simp)
    · right
      have he := (hSame t).not.mp ht
      change columnBlock (G * W) j t * (P+Q) = 0
      rw [columnBlock_product,Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro k _
      by_cases hk : k = m
      · subst k
        rw [(hOut j hj₀ hj₁).1,Matrix.zero_mul,Matrix.zero_mul]
      · by_cases hk' : k = l
        · subst k
          rw [(hOut j hj₀ hj₁).2,Matrix.zero_mul,Matrix.zero_mul]
        · rw [Matrix.mul_assoc,Matrix.mul_add,(hOP k hk t).resolve_left ht,
            (hOQ k hk' t).resolve_left he,zero_add,Matrix.mul_zero]

/-- If both source rows of a splitter share their old tile, any phase
component of size at least three that meets its targets forces all
adjoint cross responses to vanish. The two output legs can share their
old path space with each other, while their fringe is separated. -/
theorem r3_3B3_siteA_adjoint_pinch_of_internal_split (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (m l n₀ n₁ : Qubit × B) (hm : m ≠ l) (hPhase : compOf H hH n₀ = c₀)
    (hSame : ∀ t, columnBlock (localCircuit w) m t = 0 ↔ columnBlock (localCircuit w) l t = 0)
    (hIn : ∀ i, (i = n₀ ∨ i = n₁) → ∀ k, k ≠ m → k ≠ l → ∀ a d, g (a,i) (d,k) = 0)
    (hOut : ∀ j, j ≠ n₀ → j ≠ n₁ → ∀ a d, g (a,j) (d,m) = 0 ∧ g (a,j) (d,l) = 0) :
    let V := localLiftA g * localCircuit w
    ∀ i j : Qubit × B, i ≠ j →
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0 := by
  let W := localCircuit w
  let G := localLiftA g
  let V := G * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hVG : V ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hSel := pair_word_row_selectors ctx w (ctx.hG_unit _ hW).2 hPair
  have hIncoming (i : Qubit × B) (hi : i = n₀ ∨ i = n₁) (k : Qubit × B)
      (hkm : k ≠ m) (hkl : k ≠ l) : columnBlock G i k = 0 :=
    columnBlock_eq_zero_of_entries fun ⟨a,b⟩ ⟨d,e⟩ =>
      by simp [G,localLiftA_apply,hIn i hi k hkm hkl a d]
  have hOutgoing (j : Qubit × B) (hj₀ : j ≠ n₀) (hj₁ : j ≠ n₁) :
      columnBlock G j m = 0 ∧ columnBlock G j l = 0 := by
    constructor <;> apply columnBlock_eq_zero_of_entries <;> rintro ⟨a,b⟩ ⟨d,e⟩
    · simp [G,localLiftA_apply,(hOut j hj₀ hj₁ a d).1]
    · simp [G,localLiftA_apply,(hOut j hj₀ hj₁ a d).2]
  obtain ⟨P,hP,hL,hR⟩ := merged_row_selector_products G W m l n₀ n₁ hm
    (hSel m) (hSel l) hSame hIncoming hOutgoing
  apply isolated_pair_forces_adjoint_pinch ctx H hH hDiag hNe hKern c₀ hCard V hVG n₀ n₁ hPhase
  intro i hi j hj₀ hj₁
  have hij : i ≠ j := fun h => hi.elim (fun h₀ => hj₀ (h.symm.trans h₀))
    (fun h₁ => hj₁ (h.symm.trans h₁))
  apply r3_3B3_offdiag_zero_of_hermitian_support ctx H hH hDiag hNe hKern Vᴴ
    (ctx.hG_adj _ hVG) i j hij P hP
  · rw [adjoint_readout,Matrix.mul_sum]
    have he (t : Qubit × B) : P * (columnBlock V i t)ᴴ = (columnBlock V i t)ᴴ := by
      simpa only [Matrix.conjTranspose_mul,hP.eq] using congrArg Matrix.conjTranspose (hL i hi t)
    simp only [← Matrix.mul_assoc,he]
  · rw [adjoint_readout,Matrix.sum_mul]
    apply Finset.sum_eq_zero
    intro t _
    change ((columnBlock V i t)ᴴ * ctx.ω.matrix * columnBlock V j t) * P = 0
    rcases hR i hi j hj₀ hj₁ t with ht | ht
    · change columnBlock V i t = 0 at ht
      simp [ht]
    · change columnBlock V j t * P = 0 at ht
      rw [Matrix.mul_assoc,ht,Matrix.mul_zero]

omit [Nonempty B] in
private theorem two_input_adjoint_readout
    (ω : CMatrix Path Path) (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (p q u v : Qubit × B) (huv : v ≠ u)
    (hSat : ∀ t, t ≠ u → t ≠ v → columnBlock V p t = 0) :
    partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single p q 1) * V) =
      (columnBlock V p u)ᴴ * ω * columnBlock V q u +
        (columnBlock V p v)ᴴ * ω * columnBlock V q v := by
  have he := adjoint_readout ω V p q
  rw [Matrix.conjTranspose_conjTranspose] at he
  rw [he, ← Finset.sum_subset (Finset.subset_univ ({u,v} : Finset (Qubit × B)))]
  · rw [Finset.sum_insert (by simp [huv.symm]), Finset.sum_singleton]
  · intro t _ ht
    have hz : t ≠ u ∧ t ≠ v := by simpa using ht
    simp [hSat t hz.1 hz.2]

omit [Nonempty B] in
private theorem adjoint_compression_comparison
    (ω : CMatrix Path Path) (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (p q u v : Qubit × B) (huv : v ≠ u)
    (E F : Matrix Path Qubit ℂ) (K L : Qubit → Matrix Qubit Path ℂ)
    (hp : columnBlock V p u = E * K 0) (hq : columnBlock V q u = E * K 1)
    (hp' : columnBlock V p v = F * L 0) (hq' : columnBlock V q v = F * L 1)
    (hSat : ∀ t, t ≠ u → t ≠ v → columnBlock V p t = 0)
    (hAdj : partialTraceRight (Vᴴ * (ω ⊗ₖ Matrix.single p q 1) * V) = 0) :
    (K 0)ᴴ * (Eᴴ * ω * E) * K 1 + (L 0)ᴴ * (Fᴴ * ω * F) * L 1 = 0 := by
  rw [two_input_adjoint_readout ω V p q u v huv hSat, hp,hp',hq,hq'] at hAdj
  simpa only [Matrix.conjTranspose_mul,Matrix.mul_assoc] using hAdj

omit [Nonempty B] in
private theorem siteB_split_selected_entry
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (n m j : Qubit × B) (c d : Qubit) (φ ψ : ℂ)
    (hRow : Is3B3ASplitOutput g n m j c d φ ψ)
    (a b : Qubit) (t : Qubit × B) (p : Path) :
    (localLiftB g * W) ((a,b),n) (p,t) =
      if b = c then φ * W ((a,d),m) (p,t) else ψ * W ((a,d),j) (p,t) := by
  rcases p with ⟨x,y⟩
  have he := siteA_split_selected_entry (swapWholeMatrix W) g n m j c d φ ψ hRow b a t (y,x)
  rw [← localLiftB_swap, ← swapWholeMatrix_mul] at he
  exact he

private theorem split011_compression
    (D : CMatrix Qubit Qubit) (c : Qubit) (φ : Qubit → ℂ) :
    (φ 0 • Matrix.single c (0 : Qubit) (1 : ℂ))ᴴ * D * (φ 1 • Matrix.single c (1 : Qubit) (1 : ℂ)) =
      (star (φ 0) * φ 1 * D c c) • Matrix.single 0 1 (1 : ℂ) := by
  ext i j
  fin_cases c <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply,Matrix.smul_apply,Matrix.single_apply] <;> ring

private theorem pair_frame_antipodal_of_internal_compression
    (J D₀ D₁ : CMatrix Qubit Qubit) (hJ : Jᴴ * J = 1) (c : Qubit)
    (hD : D₀ = Jᴴ * D₁ * J) (hne : D₀ c c + D₁ c c ≠ 0)
    (h : D₀ c c • Matrix.single (0 : Qubit) 1 (1 : ℂ) +
      Jᴴ * (D₁ c c • Matrix.single (0 : Qubit) 1 (1 : ℂ)) * J = 0) :
    J 0 1 = 0 ∧ J 1 0 = 0 ∧
      J 0 0 * star (J 0 0) = 1 ∧ J 1 1 = -(J 0 0) := by
  let E : CMatrix Qubit Qubit := Matrix.single 0 1 1
  have hE : E ≠ 0 := fun e => (one_ne_zero : (1 : ℂ) ≠ 0) (by
    simpa [E] using congrFun (congrFun e 0) 1)
  change D₀ c c • E + Jᴴ * (D₁ c c • E) * J = 0 at h
  have hd₁ : D₁ c c ≠ 0 := by
    intro hz
    have he := h
    rw [hz,zero_smul,Matrix.mul_zero,Matrix.zero_mul,add_zero] at he
    exact hne (by rw [hz,add_zero]; exact (smul_eq_zero.mp he).resolve_right hE)
  have hd₀ : D₀ c c ≠ 0 := by
    intro hz
    have he := h
    rw [hz,zero_smul,zero_add] at he
    have hf := congrArg (fun M : CMatrix Qubit Qubit => J * M * Jᴴ) he
    have hJr := mul_eq_one_comm.mp hJ
    have hz' : D₁ c c • E = 0 := by
      change J * (Jᴴ * (D₁ c c • E) * J) * Jᴴ = J * 0 * Jᴴ at hf
      rw [show J * (Jᴴ * (D₁ c c • E) * J) * Jᴴ =
        (J * Jᴴ) * (D₁ c c • E) * (J * Jᴴ) by simp only [Matrix.mul_assoc],
        hJr,Matrix.one_mul,Matrix.mul_one,Matrix.mul_zero,Matrix.zero_mul] at hf
      exact hf
    exact hE ((smul_eq_zero.mp hz').resolve_left hd₁)
  have entries (i j : Qubit) : (Jᴴ * (D₁ c c • E) * J) i j =
      D₁ c c * (star (J 0 i) * J 1 j) := by
    simp [E,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.single_apply,Fin.sum_univ_two]
    ring
  have he (i j : Qubit) : D₀ c c * E i j + D₁ c c * (star (J 0 i) * J 1 j) = 0 := by
    simpa only [Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,entries,Matrix.zero_apply]
      using congrFun (congrFun h i) j
  have h01 : D₀ c c + D₁ c c * (star (J 0 0) * J 1 1) = 0 := by simpa [E] using he 0 1
  have h00 : J 0 0 ≠ 0 := fun hz => hd₀ (by simpa [hz] using h01)
  have h11 : J 1 1 ≠ 0 := fun hz => hd₀ (by simpa [hz] using h01)
  have hz₁ : J 1 0 = 0 := by
    have hx : D₁ c c * (star (J 0 0) * J 1 0) = 0 := by simpa [E] using he 0 0
    exact (mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd₁)).resolve_left (star_ne_zero.mpr h00)
  have hz₀ : J 0 1 = 0 := by
    have hx : D₁ c c * (star (J 0 1) * J 1 1) = 0 := by simpa [E] using he 1 1
    exact star_eq_zero.mp ((mul_eq_zero.mp ((mul_eq_zero.mp hx).resolve_left hd₁)).resolve_right h11)
  have hNorm (i : Qubit) : star (J i i) * J i i = 1 := by
    have hx := congrFun (congrFun hJ i) i
    fin_cases i <;> simpa [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hz₀,hz₁] using hx
  have hEq : D₀ c c = D₁ c c := by
    have hx := congrFun (congrFun hD c) c
    fin_cases c <;> simp [Matrix.mul_apply,Matrix.conjTranspose_apply,Fin.sum_univ_two,hz₀,hz₁] at hx ⊢
    · change D₀ 0 0 = star (J 0 0) * D₁ 0 0 * J 0 0 at hx
      rw [hx]; linear_combination D₁ 0 0 * hNorm 0
    · change D₀ 1 1 = star (J 1 1) * D₁ 1 1 * J 1 1 at hx
      rw [hx]; linear_combination D₁ 1 1 * hNorm 1
  have hx : star (J 0 0) * J 1 1 = -1 := by
    have hz : D₁ c c * (1 + star (J 0 0) * J 1 1) = 0 := by
      rw [← hEq] at hd₁
      rw [hEq] at h01
      linear_combination h01
    exact eq_neg_of_add_eq_zero_right ((mul_eq_zero.mp hz).resolve_left
      (fun h => hd₀ (hEq.trans h)))
  have hm : J 0 0 * star (J 0 0) = 1 := by rw [mul_comm,hNorm]
  have hn : J 1 1 = -(J 0 0) := by linear_combination J 0 0 * hx - J 1 1 * hm
  exact ⟨hz₀,hz₁,hm,hn⟩

open private complete_coisometric_pair readout_two_labels from
  SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private theorem pairFixedA_of_relative_blocks (ctx : QuantumContext B) (w : List (LocalLetter B))
    (hW : (localCircuit w)ᴴ * localCircuit w = 1)
    (u v n₀ n₁ : Qubit × B) (hvu : v ≠ u) (hn : n₀ ≠ n₁)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (K₀ K₁ : Matrix Qubit Path ℂ) (hK₀ : K₀ * K₀ᴴ = 1) (hK₁ : K₁ * K₁ᴴ = 1)
    (hu₀ : columnBlock (localCircuit w) n₀ u = pairRayEmbedding U 0 * K₀)
    (hu₁ : columnBlock (localCircuit w) n₁ u = pairRayEmbedding U 0 * K₁)
    (hv₀ : columnBlock (localCircuit w) n₀ v = pairRayEmbedding U 1 * (J * K₀))
    (hv₁ : columnBlock (localCircuit w) n₁ v = pairRayEmbedding U 1 * -(J * K₁))
    (hFwd : partialTraceRight (localCircuit w * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) *
      (localCircuit w)ᴴ) = 0) :
    Is3B3PairFixedA ctx w u := by
  let W := localCircuit w
  let E := pairRayEmbedding U 0
  let F := pairRayEmbedding U 1
  obtain ⟨hComp,hOut⟩ := complete_coisometric_pair W hW u n₀ n₁ hn U hU 0 K₀ K₁ hK₀ hK₁ hu₀ hu₁
  have hJr := mul_eq_one_comm.mp hJ
  have unit (K : Matrix Qubit Path ℂ) (hK : K * Kᴴ = 1) : (J * K) * (J * K)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc K Kᴴ,hK,Matrix.one_mul,hJr]
  have hUnitNeg : (-(J * K₁)) * (-(J * K₁))ᴴ = 1 := by
    simpa only [Matrix.conjTranspose_neg,Matrix.neg_mul,Matrix.mul_neg,neg_neg] using
      unit K₁ hK₁
  obtain ⟨_,hOut'⟩ := complete_coisometric_pair W hW v n₀ n₁ hn U hU 1 (J * K₀)
    (-(J * K₁)) (unit K₀ hK₀) hUnitNeg hv₀ hv₁
  have hRaw := (readout_two_labels ctx.ω.matrix W u v n₀ n₁ hn hOut).symm.trans hFwd
  rw [hu₀,hu₁,hv₀,hv₁] at hRaw
  have h := congrArg (fun R : CMatrix Path Path => Eᴴ * R * F * J) hRaw
  have hEq : K₀ * ctx.ω.matrix * K₀ᴴ = K₁ * ctx.ω.matrix * K₁ᴴ := by
    apply eq_of_sub_eq_zero
    simpa only [E,F,Matrix.conjTranspose_mul,Matrix.conjTranspose_neg,Matrix.mul_neg,
      Matrix.neg_mul,Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc (pairRayEmbedding U 0)ᴴ, pairRayEmbedding_isometry U 0 hU,
      ← Matrix.mul_assoc (pairRayEmbedding U 1)ᴴ, pairRayEmbedding_isometry U 1 hU,
      Matrix.one_mul,Matrix.mul_one,hJ,sub_eq_add_neg] using h
  refine ⟨n₀,n₁,v,U,J,K₀,K₁,hn,hvu,hU,hJ,hComp,hEq,?_,?_⟩
  · intro a b k p
    change columnBlock W k u (a,b) p = _
    by_cases h₀ : k = n₀
    · subst k; rw [hu₀,pairRayEmbedding_mul,if_pos rfl]
    · by_cases h₁ : k = n₁
      · subst k; rw [hu₁,pairRayEmbedding_mul,if_neg h₀,if_pos rfl]
      · rw [hOut k h₀ h₁,Matrix.zero_apply,if_neg h₀,if_neg h₁]
  · intro a b k p
    change columnBlock W k v (a,b) p = _
    by_cases h₀ : k = n₀
    · subst k; rw [hv₀,pairRayEmbedding_mul,if_pos rfl]
    · by_cases h₁ : k = n₁
      · subst k
        rw [hv₁,pairRayEmbedding_mul,if_neg h₀,if_pos rfl,Matrix.neg_apply,mul_neg]
      · rw [hOut' k h₀ h₁,Matrix.zero_apply,if_neg h₀,if_neg h₁]

/-- An internal split on the active site preserves a paired column once
the old and new target pairs have zero adjoint comparisons. The old
relative frame is forced to have opposite computational phases. The
spectator frame may be arbitrary. -/
theorem r3_3B3_pairFixedA_siteB_internal_split (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftB g ∈ ctx.G)
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁) (hvu : v ≠ u)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit w ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n : Qubit → Qubit × B) (hn : n 0 ≠ n 1)
    (φ ψ : Qubit → ℂ) (hPhase : ∀ d, φ d * star (φ d) = 1 ∧ ψ d * star (ψ d) = 1)
    (hRow : ∀ d, Is3B3ASplitOutput g (n d) m₀ m₁ c d (φ d) (ψ d))
    (hOld : partialTraceRight ((localCircuit w)ᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single m₀ m₁ 1) *
      localCircuit w) = 0)
    (hAdj : let V := localLiftB g * localCircuit w
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single (n 0) (n 1) 1) * V) = 0) :
    Is3B3PairFixedA ctx (w ++ [.siteB g]) u := by
  let W := localCircuit w
  let V := localLiftB g * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hV : V ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hCircuit : localCircuit (w ++ [.siteB g]) = V := by
    simp only [V,W,localCircuit_append,localCircuit,LocalLetter.toMatrix,Matrix.one_mul]
  let E := pairRayEmbedding U 0
  let F := pairRayEmbedding U 1
  let D₀ := Eᴴ * ctx.ω.matrix * E
  let D₁ := Fᴴ * ctx.ω.matrix * F
  let A (d : Qubit) : CMatrix Qubit Qubit := φ d • Matrix.single c d 1
  let B' (d : Qubit) : CMatrix Qubit Qubit := ψ d • Matrix.single (1-c) d 1
  let K (d : Qubit) : Matrix Qubit Path ℂ := A d * L₀ + B' d * L₁
  let L (d : Qubit) : Matrix Qubit Path ℂ := A d * (J * L₀) - B' d * (J * L₁)
  have hc : 1-c ≠ c := by fin_cases c <;> decide
  have hc' (b : Qubit) : b = 1-c ↔ b ≠ c := by fin_cases b <;> fin_cases c <;> decide
  obtain ⟨hL₀,hL₁,h₀₁,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have h₁₀ : L₁ * L₀ᴴ = 0 := by
    simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose,Matrix.conjTranspose_zero]
      using congrArg Matrix.conjTranspose h₀₁
  have hu₀ : columnBlock W m₀ u = E * L₀ := by
    ext ⟨a,b⟩ p
    change localCircuit w ((a,b),m₀) (p,u) = _
    simp [E,hu,pairRayEmbedding_mul]
  have hu₁ : columnBlock W m₁ u = E * L₁ := by
    ext ⟨a,b⟩ p
    change localCircuit w ((a,b),m₁) (p,u) = _
    simp [E,hu,hm.symm,pairRayEmbedding_mul]
  have hv₀ : columnBlock W m₀ v = F * (J * L₀) := by
    ext ⟨a,b⟩ p
    change localCircuit w ((a,b),m₀) (p,v) = _
    simp [F,hv,pairRayEmbedding_mul]
  have hv₁ : columnBlock W m₁ v = F * -(J * L₁) := by
    ext ⟨a,b⟩ p
    change localCircuit w ((a,b),m₁) (p,v) = _
    simp [F,hv,hm.symm,pairRayEmbedding_mul,mul_neg]
  have sat (k : Qubit × B) (hk : k = m₀ ∨ k = m₁) (t : Qubit × B) (htu : t ≠ u) (htv : t ≠ v) :
      ∀ a b p, W ((a,b),k) (p,t) = 0 := by
    rcases hk with hk | hk
    · rw [hk]
      exact fun a b p => r3_3B3_T2A_row_sat W (ctx.hG_unit _ hW).2 u v m₀ hvu U J
        (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ) L₀ hL₀ 1 (by simp)
        (fun i j r => by simp [W,hu]) (fun i j r => by simp [W,hv]) a b p t htu htv
    · rw [hk]
      exact fun a b p => r3_3B3_T2A_row_sat W (ctx.hG_unit _ hW).2 u v m₁ hvu U J
        (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ) L₁ hL₁ (-1) (by simp)
        (fun i j r => by simp [W,hu,hm.symm]) (fun i j r => by simp [W,hv,hm.symm]) a b p t htu htv
  have hD : D₀ = Jᴴ * D₁ * J := by
    have he := adjoint_compression_comparison ctx.ω.matrix W m₀ m₁ u v hvu E F
      (fun d => if d = 0 then L₀ else L₁) (fun d => if d = 0 then J * L₀ else -(J * L₁))
      (by simpa using hu₀) (by simpa using hu₁) (by simpa using hv₀) (by simpa using hv₁)
      (fun t htu htv => columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => sat m₀ (Or.inl rfl) t htu htv a b p)
      hOld
    simp only [if_neg (by decide : (1 : Qubit) ≠ 0)] at he
    change L₀ᴴ * D₀ * L₁ + (J * L₀)ᴴ * D₁ * -(J * L₁) = 0 at he
    have hs := congrArg (fun M : CMatrix Path Path => L₀ * M * L₁ᴴ) he
    apply eq_of_sub_eq_zero
    simp only [Matrix.conjTranspose_mul, Matrix.add_mul,Matrix.mul_add,Matrix.mul_neg,Matrix.neg_mul,
      Matrix.mul_zero,Matrix.zero_mul,Matrix.mul_assoc,
      ← Matrix.mul_assoc L₀ L₀ᴴ,
      hL₀,hL₁,Matrix.one_mul,Matrix.mul_one,sub_eq_add_neg] at hs ⊢
    exact hs
  have hd : D₀ c c + D₁ c c ≠ 0 := by
    let R : CMatrix Qubit Qubit := fun a a' => ctx.ω.matrix (a,c) (a',c)
    have hD' (s : Qubit) : ((pairRayEmbedding U s)ᴴ * ctx.ω.matrix * pairRayEmbedding U s) c c =
        (Uᴴ * R * U) s s := by
      fin_cases c <;> simp [R,pairRayEmbedding,Matrix.mul_apply,Matrix.conjTranspose_apply,
        Fintype.sum_prod_type,Fin.sum_univ_two]
    have hTrace : R.trace = (1/2 : ℂ) := by
      have htr := ctx.ω.trace_one
      have he (a t : Qubit) : ctx.ω.matrix (a,t) (a,t) = R a a := by
        fin_cases c <;> fin_cases t <;> simp [R,hEqB a a]
      rw [Matrix.trace] at htr
      simp only [Matrix.diag_apply,Fintype.sum_prod_type, he, Fin.sum_univ_two] at htr
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]
      linear_combination htr / 2
    change ((pairRayEmbedding U 0)ᴴ * ctx.ω.matrix * pairRayEmbedding U 0) c c +
      ((pairRayEmbedding U 1)ᴴ * ctx.ω.matrix * pairRayEmbedding U 1) c c ≠ 0
    rw [hD',hD',← show (Uᴴ * R * U).trace = (Uᴴ * R * U) 0 0 + (Uᴴ * R * U) 1 1 from by
      simp only [Matrix.trace,Fin.sum_univ_two,Matrix.diag_apply]]
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,mul_eq_one_comm.mp hU,Matrix.one_mul,hTrace]
    norm_num
  have out (d : Qubit) : columnBlock V (n d) u = E * K d ∧ columnBlock V (n d) v = F * L d := by
    have row₀ (b : Qubit) (p : Path) : K d b p =
        if b = c then φ d * L₀ d p else ψ d * L₁ d p := by
      fin_cases d <;> fin_cases c <;> fin_cases b <;>
        simp [K,A,B',Matrix.mul_apply,Matrix.single_apply]
    have row₁ (b : Qubit) (p : Path) : L d b p =
        if b = c then φ d * (J * L₀) d p else -(ψ d * (J * L₁) d p) := by
      fin_cases d <;> fin_cases c <;> fin_cases b <;>
        simp [L,A,B',Matrix.mul_apply,Matrix.single_apply,Fin.sum_univ_two]
    constructor
    · ext ⟨a,b⟩ p
      change (localLiftB g * W) ((a,b),n d) (p,u) = _
      rw [siteB_split_selected_entry W g (n d) m₀ m₁ c d (φ d) (ψ d) (hRow d),
        pairRayEmbedding_mul,row₀]
      by_cases hb : b = c <;> simp [W,hu,hm.symm,hb] <;> ring
    · ext ⟨a,b⟩ p
      change (localLiftB g * W) ((a,b),n d) (p,v) = _
      rw [siteB_split_selected_entry W g (n d) m₀ m₁ c d (φ d) (ψ d) (hRow d),
        pairRayEmbedding_mul,row₁]
      by_cases hb : b = c <;> simp [W,hv,hm.symm,hb] <;> ring
  have adj := adjoint_compression_comparison ctx.ω.matrix V (n 0) (n 1) u v hvu E F K L
    (out 0).1 (out 1).1 (out 0).2 (out 1).2
    (fun t htu htv => columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p => by
      change (localLiftB g * W) ((a,b),n 0) (p,t) = 0
      rw [siteB_split_selected_entry W g (n 0) m₀ m₁ c 0 (φ 0) (ψ 0) (hRow 0)]
      simp [sat m₀ (Or.inl rfl) t htu htv, sat m₁ (Or.inr rfl) t htu htv])
    hAdj
  have hK (d : Qubit) : K d * L₀ᴴ = A d := by
    simp [K,Matrix.add_mul,Matrix.mul_assoc,hL₀,h₁₀]
  have hL (d : Qubit) : L d * L₀ᴴ = A d * J := by
    simp [L,Matrix.sub_mul,Matrix.mul_assoc,hL₀,h₁₀]
  have compressed : (A 0)ᴴ * D₀ * A 1 + Jᴴ * ((A 0)ᴴ * D₁ * A 1) * J = 0 := by
    have hK' : L₀ * (K 0)ᴴ = (A 0)ᴴ := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (hK 0)
    have hL' : L₀ * (L 0)ᴴ = (A 0 * J)ᴴ := by
      simpa only [Matrix.conjTranspose_mul,Matrix.conjTranspose_conjTranspose] using congrArg Matrix.conjTranspose (hL 0)
    change (K 0)ᴴ * D₀ * K 1 + (L 0)ᴴ * D₁ * L 1 = 0 at adj
    have he := congrArg (fun M : CMatrix Path Path => L₀ * M * L₀ᴴ) adj
    simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_zero,Matrix.zero_mul] at he
    rw [show L₀ * ((K 0)ᴴ * D₀ * K 1) * L₀ᴴ =
        (L₀ * (K 0)ᴴ) * D₀ * (K 1 * L₀ᴴ) by simp only [Matrix.mul_assoc],
      show L₀ * ((L 0)ᴴ * D₁ * L 1) * L₀ᴴ =
        (L₀ * (L 0)ᴴ) * D₁ * (L 1 * L₀ᴴ) by simp only [Matrix.mul_assoc],
      hK',hL',hK,hL,Matrix.conjTranspose_mul] at he
    simpa only [Matrix.mul_assoc] using he
  change ((φ 0 • Matrix.single c (0 : Qubit) (1 : ℂ))ᴴ * D₀ *
      (φ 1 • Matrix.single c (1 : Qubit) (1 : ℂ))) +
    Jᴴ * ((φ 0 • Matrix.single c (0 : Qubit) (1 : ℂ))ᴴ * D₁ *
      (φ 1 • Matrix.single c (1 : Qubit) (1 : ℂ))) * J = 0 at compressed
  rw [split011_compression D₀ c φ,split011_compression D₁ c φ] at compressed
  have hφ (d : Qubit) : φ d ≠ 0 := fun he => by have := (hPhase d).1; simp [he] at this
  have hCoeff : star (φ 0) * φ 1 ≠ 0 := mul_ne_zero (star_ne_zero.mpr (hφ 0)) (hφ 1)
  have he : D₀ c c • Matrix.single 0 1 (1 : ℂ) +
      Jᴴ * (D₁ c c • Matrix.single 0 1 (1 : ℂ)) * J = 0 := by
    have ht : (star (φ 0) * φ 1) •
        (D₀ c c • Matrix.single 0 1 (1 : ℂ) + Jᴴ * (D₁ c c • Matrix.single 0 1 (1 : ℂ)) * J) = 0 := by
      simpa only [smul_add,Matrix.mul_smul,Matrix.smul_mul,smul_smul] using compressed
    exact (smul_eq_zero.mp ht).resolve_left hCoeff
  obtain ⟨hj₀,hj₁,hjN,hjS⟩ := pair_frame_antipodal_of_internal_compression J D₀ D₁ hJ c hD hd he
  let J' : CMatrix Qubit Qubit := Matrix.diagonal (fun b => if b = c then J 0 0 else -(J 0 0))
  have hJ' : J'ᴴ * J' = 1 := by
    ext b b'
    fin_cases b <;> fin_cases b' <;> fin_cases c <;>
      simp [J',Matrix.mul_apply,Fin.sum_univ_two] <;> first | exact hjN | exact (mul_comm _ _).trans hjN
  have rel (d : Qubit) : L d = if d = 0 then J' * K d else -(J' * K d) := by
    ext a p
    fin_cases d <;> fin_cases c <;> fin_cases a <;>
      simp [L,K,A,B',J',Matrix.mul_apply,Matrix.single_apply,
        Fin.sum_univ_two,hj₀,hj₁,hjS] <;> ring
  have unit (d : Qubit) : K d * (K d)ᴴ = 1 := by
    have hA : A d * (A d)ᴴ = Matrix.single c c 1 := by
      ext a b
      fin_cases d <;> fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp [A,Matrix.mul_apply,Matrix.single_apply] <;> first | exact (hPhase 0).1 | exact (hPhase 1).1
    have hB : B' d * (B' d)ᴴ = Matrix.single (1-c) (1-c) 1 := by
      ext a b
      fin_cases d <;> fin_cases c <;> fin_cases a <;> fin_cases b <;>
        simp [B',Matrix.mul_apply,Matrix.single_apply] <;> first | exact (hPhase 0).2 | exact (hPhase 1).2
    have hSum : A d * (A d)ᴴ + B' d * (B' d)ᴴ = 1 := by
      rw [hA,hB]
      ext a b
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp
    simp only [K,Matrix.conjTranspose_add,Matrix.mul_add,Matrix.add_mul,Matrix.conjTranspose_mul,
      Matrix.mul_assoc,← Matrix.mul_assoc L₀ L₀ᴴ,← Matrix.mul_assoc L₀ L₁ᴴ,
      ← Matrix.mul_assoc L₁ L₀ᴴ,← Matrix.mul_assoc L₁ L₁ᴴ,hL₀,hL₁,h₀₁,h₁₀,
      Matrix.one_mul,Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add]
    exact hSum
  have hfwd : partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u v 1) * Vᴴ) = 0 := by
    let R (K₀ K₁ : Matrix Qubit Path ℂ) (k : Qubit × B) :=
      if k = m₀ then K₀ else if k = m₁ then K₁ else 0
    apply r3_3B3_siteB_offdiag_zero_of_orthogonal_A ctx H hH hDiag hNe hKern
      g W hg hW u v hvu.symm U hU 0 (R L₀ L₁) (R (J * L₀) (-(J * L₁)))
    · intro a b k p
      by_cases h₀ : k = m₀
      · simp [R,W,hu,h₀]
      · by_cases h₁ : k = m₁ <;> simp [W,hu,R,h₀,h₁,hm.symm]
    · intro a b k p
      by_cases h₀ : k = m₀
      · simp [R,W,hv,h₀]
      · by_cases h₁ : k = m₁ <;> simp [W,hv,R,h₀,h₁,hm.symm,mul_neg]
  refine pairFixedA_of_relative_blocks ctx _ (by rw [hCircuit]; exact (ctx.hG_unit _ hV).1)
    u v (n 0) (n 1) hvu hn U J' hU hJ' (K 0) (K 1) (unit 0) (unit 1) ?_ ?_ ?_ ?_ ?_
  · rw [hCircuit]; exact (out 0).1
  · rw [hCircuit]; exact (out 1).1
  · rw [hCircuit,(out 0).2,rel 0,if_pos rfl]
  · rw [hCircuit,(out 1).2,rel 1,if_neg (by decide : (1 : Qubit) ≠ 0)]
  · rw [hCircuit]; exact hfwd

omit [Nonempty B] in
private theorem adjoint_population_entry
    (ω : CMatrix Path Path) (V : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B)))
    (u k l : Qubit × B) :
    compressedEffect ω Vᴴ u l k = ((columnBlock V k u)ᴴ * ω * columnBlock V l u).trace := by
  rw [← show (compressedEffect ω Vᴴ u * Matrix.single k l 1).trace =
      compressedEffect ω Vᴴ u l k from by simp [Matrix.trace_mul_single],
    compressedEffect_trace_eq_diag_sum,Matrix.conjTranspose_conjTranspose,Matrix.trace]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [columnBlock,Matrix.of_apply,Matrix.mul_apply,Matrix.conjTranspose_apply,
    Matrix.kroneckerMap_apply,Matrix.diag_apply]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_eq_single l]
  · congr 1
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single k]
    · simp
    · intro t _ ht
      simp [Ne.symm ht]
    · simp
  · intro t _ ht
    rw [Finset.sum_eq_zero]
    · simp
    · intro x _
      simp [Ne.symm ht]
  · simp

omit [Nonempty B] in
private theorem graph_not_matching
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hDeg : ∀ i, ∃ y, ∀ j, j ≠ i → j ≠ y → H j i = 0) : False := by
  obtain ⟨i,hi,_,_,_⟩ := Finset.one_lt_card.mp (show 1 < (compSet H hH c₀).card by omega)
  obtain ⟨j,hji⟩ := component_incident H hH c₀ (by omega) i hi
  have hij : i ≠ j := fun e => hji (by rw [← e,hDiag])
  obtain ⟨y,hy⟩ := hDeg i
  have hjy : j = y := by
    by_contra he
    exact hji (hy j hij.symm he)
  obtain ⟨z,hz⟩ := hDeg j
  have hEdge : graphAdj H j i := ⟨hij.symm,hji⟩
  have hiz : i = z := by
    by_contra he
    exact (graphAdj_symm H hH hEdge).2 (hz i hij he)
  have hReach (k : Qubit × B) (hr : graphReach H i k) : k = i ∨ k = j := by
    induction hr with
    | refl => exact Or.inl rfl
    | @tail a b _ hab ih =>
      rcases ih with rfl | rfl
      · right
        by_contra hbj
        exact (graphAdj_symm H hH hab).2 (hy b hab.1.symm (fun he => hbj (he.trans hjy.symm)))
      · left
        by_contra hbi
        exact (graphAdj_symm H hH hab).2 (hz b hab.1.symm (fun he => hbi (he.trans hiz.symm)))
  have hSub : compSet H hH c₀ ⊆ ({i,j} : Finset (Qubit × B)) := by
    intro k hk
    have he := (compOf_eq_iff H hH i k).mp ((Finset.mem_filter.mp hi).2.trans (Finset.mem_filter.mp hk).2.symm)
    simpa using hReach k he
  have hLe := (Finset.card_le_card hSub).trans Finset.card_le_two
  omega

open private split_or_local_disjoint from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

/-- Every adjoint population effect of a split-or-local append to a paired
prefix is diagonal. Each old input has mutually orthogonal path rows.
The inverse split pairs therefore give a matching of possible population
overlaps, which the large strict phase component excludes. -/
theorem r3_3B3_siteA_adjoint_population_diagonal (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S) :
    let V := localLiftA g * localCircuit w
    ∀ u k l : Qubit × B, k ≠ l → compressedEffect ctx.ω.matrix Vᴴ u l k = 0 := by
  dsimp only
  let W := localCircuit w
  let G := localLiftA g
  let V := G * W
  have hW := localCircuit_mem_G_of_3B3 ctx w hMem
  have hV : V ∈ ctx.G := ctx.hG_mul _ hg _ hW
  have hGl := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  obtain ⟨S',hS'⟩ := isR3SplitOrLocal_conjTranspose g S hSplit (mul_eq_one_comm.mp hGl)
  have cross (u m n : Qubit × B) (hn : n ≠ m) :
      columnBlock W n u * (columnBlock W m u)ᴴ = 0 := by
    obtain ⟨P,hP,hL,hR⟩ := pair_word_row_selectors ctx w (ctx.hG_unit _ hW).2 hPair m
    rcases hR n hn u with hz | hz
    · rw [hz,Matrix.conjTranspose_zero,Matrix.mul_zero]
    · have he : P * (columnBlock W m u)ᴴ = (columnBlock W m u)ᴴ := by
        simpa only [Matrix.conjTranspose_mul,hP.eq] using congrArg Matrix.conjTranspose (hL u)
      rw [← he,← Matrix.mul_assoc,hz,Matrix.zero_mul]
  intro u k l hkl
  let M := compressedEffect ctx.ω.matrix Vᴴ u
  obtain ⟨d,z,hZ⟩ : InStrictB2L H M := mem_L_complex_of_ann_kern H hDiag hNe M
    (fun X hX hTr => (ctx.hAnn _ (ctx.hG_adj _ hV) X ((hKern X).mpr ⟨hX,hTr⟩)).2 u)
  have hOff (i j : Qubit × B) (hij : i ≠ j) : M j i = z * H j i := by
    simpa [Matrix.add_apply,Matrix.diagonal_apply,hij.symm,Matrix.smul_apply,smul_eq_mul]
      using congrFun (congrFun hZ j) i
  have hz : z = 0 := by
    by_contra hz
    apply graph_not_matching H hH hDiag c₀ hCard
    intro i
    obtain ⟨j,hj⟩ := split_or_local_disjoint gᴴ
      (by simpa only [Matrix.conjTranspose_conjTranspose] using hGl) S' hS' i
    refine ⟨j,fun p hpi hpj => ?_⟩
    have hSep (m : Qubit × B) : columnBlock G i m = 0 ∨ columnBlock G p m = 0 := by
      rcases hj p hpi hpj m with ha | ha
      · exact Or.inl (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ ⟨d,e⟩ => by
          have h := star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply] using ha d a)
          simp [G,localLiftA_apply,h])
      · exact Or.inr (columnBlock_eq_zero_of_entries fun ⟨a,b⟩ ⟨d,e⟩ => by
          have h := star_eq_zero.mp (by simpa only [Matrix.conjTranspose_apply] using ha d a)
          simp [G,localLiftA_apply,h])
    have hZero : columnBlock V p u * (columnBlock V i u)ᴴ = 0 := by
      change columnBlock (G * W) p u * (columnBlock (G * W) i u)ᴴ = 0
      rw [columnBlock_product, columnBlock_product,Matrix.conjTranspose_sum,Matrix.sum_mul]
      apply Finset.sum_eq_zero
      intro m _
      rw [Matrix.mul_sum]
      apply Finset.sum_eq_zero
      intro n _
      by_cases hm : m = n
      · subst n
        rcases hSep m with he | he <;> simp [he]
      · simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (columnBlock W m u),
          cross u n m hm,Matrix.zero_mul,Matrix.mul_zero]
    have hM : M p i = 0 := by
      change compressedEffect ctx.ω.matrix Vᴴ u p i = 0
      rw [adjoint_population_entry,Matrix.trace_mul_comm]
      rw [show columnBlock V p u * ((columnBlock V i u)ᴴ * ctx.ω.matrix) =
        (columnBlock V p u * (columnBlock V i u)ᴴ) * ctx.ω.matrix from (Matrix.mul_assoc _ _ _).symm,
        hZero,Matrix.zero_mul,Matrix.trace_zero]
    rw [hOff i p hpi.symm] at hM
    exact (mul_eq_zero.mp hM).resolve_left hz
  change M l k = 0
  rw [hOff k l hkl,hz,zero_mul]

private theorem isZNorm2_of_column_product_zero (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (h : U 0 0 * star (U 1 0) = 0) : IsZNorm2 U := by
  have hZ := isZNorm2_of_row_product_zero Uᴴ
    (by simpa only [Matrix.conjTranspose_conjTranspose] using mul_eq_one_comm.mp hU)
    (by simpa [Matrix.conjTranspose_apply,mul_comm] using congrArg star h)
  rcases hZ with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩
  · exact Or.inl ⟨star_eq_zero.mp h₀,star_eq_zero.mp h₁⟩
  · exact Or.inr ⟨star_eq_zero.mp h₁,star_eq_zero.mp h₀⟩

/-- A split that meets just one row of a paired-A column forces that
column's A frame to be computational. -/
theorem r3_3B3_exterior_split_forces_ZNorm (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u m j : Qubit × B) (c : Qubit) (n : Qubit → Qubit × B) (hn : n 0 ≠ n 1)
    (φ ψ : Qubit → ℂ) (hφ : ∀ d, φ d ≠ 0)
    (hRoute : ∀ d, Is3B3ASplitOutput g (n d) m j c d (φ d) (ψ d))
    (U : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1)
    (L : CMatrix Qubit Path) (hL : L * Lᴴ = 1)
    (hm : ∀ a b p, localCircuit w ((a,b),m) (p,u) = U a 0 * L b p)
    (hj : ∀ a b p, localCircuit w ((a,b),j) (p,u) = 0) : IsZNorm2 U := by
  let V := localLiftA g * localCircuit w
  let E := pairRayEmbedding (colorFrame c) 0
  have hb (d : Qubit) : columnBlock V (n d) u = (φ d * U d 0) • (E * L) := by
    ext ⟨a,b⟩ p
    change (localLiftA g * localCircuit w) ((a,b),n d) (p,u) = _
    rw [siteA_split_selected_entry _ g (n d) m j c d (φ d) (ψ d) (hRoute d)]
    simp only [Matrix.smul_apply,smul_eq_mul,E,pairRayEmbedding_mul]
    by_cases ha : a = c <;> simp [ha,hm,hj,colorFrame,mul_assoc]
  have hTrace : (Eᴴ * ctx.ω.matrix * E).trace = (1 : ℂ) / 2 := by
    change ((pairRayEmbedding (colorFrame c) 0)ᴴ * ctx.ω.matrix *
      pairRayEmbedding (colorFrame c) 0).trace = _
    rw [colorFrame_compression _ c 0 hEq]
    have htr := ctx.ω.trace_one
    rw [Matrix.trace] at htr ⊢
    simp only [Fintype.sum_prod_type,Matrix.diag_apply,Fin.sum_univ_two,Matrix.of_apply] at htr ⊢
    rw [← hEq 0 0,← hEq 1 1] at htr
    linear_combination htr / 2
  have h := r3_3B3_siteA_adjoint_population_diagonal ctx H hH hDiag hNe hKern c₀ hCard
    w hMem hPair g hg S hSplit u (n 0) (n 1) hn
  change compressedEffect ctx.ω.matrix Vᴴ u (n 1) (n 0) = 0 at h
  simp only [adjoint_population_entry,hb,Matrix.conjTranspose_smul,Matrix.smul_mul,Matrix.mul_smul,
    smul_smul,Matrix.trace_smul,smul_eq_mul] at h
  have ht : (((E * L)ᴴ * ctx.ω.matrix) * (E * L)).trace = (1 : ℂ) / 2 := by
    rw [Matrix.conjTranspose_mul,show Lᴴ * Eᴴ * ctx.ω.matrix * (E * L) =
      Lᴴ * (Eᴴ * ctx.ω.matrix * E) * L by simp only [Matrix.mul_assoc],
      Matrix.trace_mul_comm,← Matrix.mul_assoc L Lᴴ,hL,Matrix.one_mul,hTrace]
  rw [ht] at h
  have h' : star (U 0 0) * U 1 0 = 0 := by
    simp only [star_mul] at h
    have he : (star (φ 0) * φ 1) * (star (U 0 0) * U 1 0) * ((1 : ℂ) / 2) = 0 := by
      linear_combination h
    exact (mul_eq_zero.mp ((mul_eq_zero.mp he).resolve_right (by norm_num))).resolve_left
      (mul_ne_zero (star_ne_zero.mpr (hφ 0)) (hφ 1))
  exact isZNorm2_of_column_product_zero U hU (by
    simpa [star_mul,mul_comm] using congrArg star h')

open private admitted_word_swap from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

/-- The two legs of an internal paired-B split retain their paired-B type
when their new adjoint comparison vanishes. The comparison on the old
legs follows from the paired prefix. -/
theorem r3_3B3_pairFixedB_siteA_internal_split (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁) (hvu : v ≠ u)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : Matrix Qubit Path ℂ) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n : Qubit → Qubit × B) (hn : n 0 ≠ n 1)
    (φ ψ : Qubit → ℂ) (hPhase : ∀ d, φ d * star (φ d) = 1 ∧ ψ d * star (ψ d) = 1)
    (hRow : ∀ d, Is3B3ASplitOutput g (n d) m₀ m₁ c d (φ d) (ψ d))
    (hAdj : let V := localLiftA g * localCircuit w
      partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single (n 0) (n 1) 1) * V) = 0) :
    Is3B3PairFixedB ctx (w ++ [.siteA g]) u := by
  have hs (X : CMatrix (Qubit × B) (Qubit × B)) :=
    (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)
  have hg' : localLiftB g ∈ ctx.swap.G := by
    change swapWholeMatrix (localLiftB g) ∈ ctx.G
    rwa [localLiftB_swap]
  have hOld := r3_3B3_pairWord_adjoint_offdiag_zero ctx.swap H hH hDiag hNe hs c₀ hCard
    _ (admitted_word_swap ctx w hMem) (is3B3PairWord_swap ctx w hPair) m₀ m₁ hm
  have hAdj' : let V := localLiftB g * localCircuit (w.map LocalLetter.swap)
      partialTraceRight (Vᴴ * (ctx.swap.ω.matrix ⊗ₖ Matrix.single (n 0) (n 1) 1) * V) = 0 := by
    dsimp only at hAdj ⊢
    rw [← localCircuit_swap,← localLiftA_swap,← swapWholeMatrix_mul]
    have he := swap_matter_readout ctx (localLiftA g * localCircuit w)ᴴ
      (Matrix.single (n 0) (n 1) (1 : ℂ))
    rw [Matrix.conjTranspose_conjTranspose,swapWholeMatrix_conjTranspose,hAdj,
      Matrix.conjTranspose_conjTranspose] at he
    exact he
  have h := r3_3B3_pairFixedA_siteB_internal_split ctx.swap H hH hDiag hNe hs hEqA
    _ (admitted_word_swap ctx w hMem) g hg' u v m₀ m₁ hm hvu U J hU hJ L₀ L₁ hComp
    hu hv c n hn φ ψ hPhase hRow hOld hAdj'
  simpa only [Is3B3PairFixedB,List.map_append,List.map_cons,List.map_nil,LocalLetter.swap] using h

/-- An internal paired-B split whose target meets the large phase
component preserves the paired-B type. The strict kernel discharges the
new adjoint comparison using the saturation of the old pair. -/
theorem r3_3B3_pairFixedB_siteA_internal_split_of_incident_target (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (u v m₀ m₁ : Qubit × B) (hm : m₀ ≠ m₁) (hvu : v ≠ u)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : CMatrix Qubit Path) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,u) =
      if k = m₀ then U a 0 * L₀ b p else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit (w.map LocalLetter.swap) ((a,b),k) (p,v) =
      if k = m₀ then U a 1 * (J * L₀) b p else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n : Qubit → Qubit × B) (hn : n 0 ≠ n 1)
    (φ ψ : Qubit → ℂ) (hPhase : ∀ d, φ d * star (φ d) = 1 ∧ ψ d * star (ψ d) = 1)
    (hRow : ∀ d, Is3B3ASplitOutput g (n d) m₀ m₁ c d (φ d) (ψ d))
    (hOut : ∀ j, j ≠ n 0 → j ≠ n 1 → ∀ a d, g (a,j) (d,m₀) = 0 ∧ g (a,j) (d,m₁) = 0)
    (hIncident : compOf H hH (n 0) = c₀) :
    Is3B3PairFixedB ctx (w ++ [.siteA g]) u := by
  let W' := localCircuit (w.map LocalLetter.swap)
  have hW' := localCircuit_mem_G_of_3B3 ctx.swap _ (admitted_word_swap ctx w hMem)
  have hWr : W' * W'ᴴ = 1 := (ctx.swap.hG_unit _ hW').2
  obtain ⟨hL₀,hL₁,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hBlock (k : Qubit × B) (t : Qubit × B) :
      columnBlock W' k t = swapPathMatrix (columnBlock (localCircuit w) k t) := by
    rw [show W' = swapWholeMatrix (localCircuit w) from (localCircuit_swap w).symm]
    rfl
  have hZero (k : Qubit × B) (t : Qubit × B) :
      columnBlock W' k t = 0 ↔ columnBlock (localCircuit w) k t = 0 := by
    rw [hBlock]
    constructor
    · intro h
      simpa only [swapPathMatrix_involutive] using congrArg swapPathMatrix h
    · intro h
      rw [h]
      rfl
  have hU₀ : ∀ a b p, W' ((a,b),m₀) (p,u) = U a 0 * L₀ b p := by simp [W',hu]
  have hU₁ : ∀ a b p, W' ((a,b),m₁) (p,u) = U a 0 * L₁ b p := by simp [W',hu,hm.symm]
  have hV₀ : ∀ a b p, W' ((a,b),m₀) (p,v) = U a 1 * (J * L₀) b p := by simp [W',hv]
  have hV₁ : ∀ a b p, W' ((a,b),m₁) (p,v) = -(U a 1 * (J * L₁) b p) := by simp [W',hv,hm.symm]
  have detect (k t : Qubit × B) (e : Qubit) (L : CMatrix Qubit Path)
      (hl : L * Lᴴ = 1) (hEntries : ∀ a b p, W' ((a,b),k) (p,t) = U a e * L b p) :
      columnBlock W' k t ≠ 0 := by
    have hB : columnBlock W' k t = pairRayEmbedding U e * L :=
      Matrix.ext fun ⟨a,b⟩ p => (hEntries a b p).trans (pairRayEmbedding_mul U e L a b p).symm
    intro hz
    have he : pairRayEmbedding U e = 0 := by
      have hx := congrArg (fun M : CMatrix Path Path => M * Lᴴ) (hB.symm.trans hz)
      simpa only [Matrix.mul_assoc,hl,Matrix.mul_one,Matrix.zero_mul] using hx
    have hi := pairRayEmbedding_isometry U e hU
    rw [he,Matrix.conjTranspose_zero,Matrix.mul_zero] at hi
    exact zero_ne_one hi
  have hJL (L : CMatrix Qubit Path) (hl : L * Lᴴ = 1) : J * L * (J * L)ᴴ = 1 := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc L Lᴴ,hl,
      Matrix.one_mul,mul_eq_one_comm.mp hJ]
  have hNeg : (-(J * L₁)) * (-(J * L₁))ᴴ = 1 := by simpa using hJL L₁ hL₁
  have hSame (t : Qubit × B) : columnBlock (localCircuit w) m₀ t = 0 ↔
      columnBlock (localCircuit w) m₁ t = 0 := by
    rw [← hZero,← hZero]
    by_cases htu : t = u
    · subst t
      exact iff_of_false (detect m₀ u 0 L₀ hL₀ hU₀) (detect m₁ u 0 L₁ hL₁ hU₁)
    · by_cases htv : t = v
      · subst t
        exact iff_of_false (detect m₀ v 1 _ (hJL L₀ hL₀) hV₀)
          (detect m₁ v 1 _ hNeg (by simpa only [Matrix.neg_apply,mul_neg] using hV₁))
      · have hz₀ : columnBlock W' m₀ t = 0 := columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p =>
          r3_3B3_T2A_row_sat W' hWr u v m₀ hvu U J (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ)
            L₀ hL₀ 1 (by simp) hU₀ (by simpa using hV₀) a b p t htu htv
        have hz₁ : columnBlock W' m₁ t = 0 := columnBlock_eq_zero_of_entries fun ⟨a,b⟩ p =>
          r3_3B3_T2A_row_sat W' hWr u v m₁ hvu U J (mul_eq_one_comm.mp hU) (mul_eq_one_comm.mp hJ)
            L₁ hL₁ (-1) (by simp) hU₁ (by simpa using hV₁) a b p t htu htv
        simp [hz₀,hz₁]
  have hIn (j : Qubit × B) (hj : j = n 0 ∨ j = n 1)
      (k : Qubit × B) (hk₀ : k ≠ m₀) (hk₁ : k ≠ m₁) (a d : Qubit) :
      g (a,j) (d,k) = 0 := by
    rcases hj with hj | hj
    · rw [hj,hRow 0]; simp [hk₀,hk₁]
    · rw [hj,hRow 1]; simp [hk₀,hk₁]
  have hAdj := r3_3B3_siteA_adjoint_pinch_of_internal_split ctx H hH hDiag hNe hKern c₀ hCard
    w hMem hPair g hg m₀ m₁ (n 0) (n 1) hm hIncident hSame hIn hOut
  exact r3_3B3_pairFixedB_siteA_internal_split ctx H hH hDiag hNe hKern c₀ hCard hEqA
    w hMem hPair g hg u v m₀ m₁ hm hvu U J hU hJ L₀ L₁ hComp hu hv
    c n hn φ ψ hPhase hRow (hAdj (n 0) (n 1) hn)

/-- Exterior paired-A reconstruction with common output color and
coisometric competitor rows. The old computational frame is derived
from the strict population effects of the appended word. -/
theorem r3_3B3_pairFixedA_siteA_exterior_of_common_routes (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (hMem : ∀ l ∈ w, l.toMatrix ∈ ctx.G)
    (hPair : Is3B3PairWord ctx w)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (S : Set (Qubit × B)) (hSplit : IsR3SplitOrLocal g S)
    (u v m₀ m₁ j₀ j₁ : Qubit × B) (hm : m₀ ≠ m₁) (hvu : v ≠ u)
    (hj₀ : j₀ ≠ m₀ ∧ j₀ ≠ m₁)
    (U J : CMatrix Qubit Qubit) (hU : Uᴴ * U = 1) (hJ : Jᴴ * J = 1)
    (L₀ L₁ : CMatrix Qubit Path) (hComp : L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1)
    (hu : ∀ a b k p, localCircuit w ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0)
    (hv : ∀ a b k p, localCircuit w ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)
    (c : Qubit) (n₀ n₁ : Qubit → Qubit × B) (hn₀ : n₀ 0 ≠ n₀ 1)
    (hn : ∀ d, n₀ d ≠ n₁ d)
    (φ₀ φ₁ ψ₀ ψ₁ : Qubit → ℂ)
    (hPhase₀ : ∀ d, φ₀ d * star (φ₀ d) = 1 ∧ ψ₀ d * star (ψ₀ d) = 1)
    (hPhase₁ : ∀ d, φ₁ d * star (φ₁ d) = 1 ∧ ψ₁ d * star (ψ₁ d) = 1)
    (hRow₀ : ∀ d, Is3B3ASplitOutput g (n₀ d) m₀ j₀ c d (φ₀ d) (ψ₀ d))
    (hRow₁ : ∀ d, Is3B3ASplitOutput g (n₁ d) m₁ j₁ c d (φ₁ d) (ψ₁ d))
    (v₀ v₁ : Qubit → Qubit × B) (hv₀ : ∀ d, v₀ d ≠ u) (hv₁ : ∀ d, v₁ d ≠ u)
    (K₀ K₁ : Qubit → CMatrix Qubit Path)
    (hK₀ : ∀ d, K₀ d * (K₀ d)ᴴ = 1) (hK₁ : ∀ d, K₁ d * (K₁ d)ᴴ = 1)
    (hCompetitor₀ : ∀ d b p t, localCircuit w ((d,b),j₀) (p,t) =
      if t = v₀ d then K₀ d b p else 0)
    (hCompetitor₁ : ∀ d b p t, localCircuit w ((d,b),j₁) (p,t) =
      if t = v₁ d then K₁ d b p else 0)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ d, partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single u (v₀ d) 1) * Vᴴ) = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ d, v₀ d = v₁ d →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single (n₀ d) (n₁ d) 1) * V) = 0) :
    Is3B3PairFixedA ctx (w ++ [.siteA g]) u := by
  obtain ⟨hL₀,_,_,_⟩ := pair_leg_coisometries L₀ L₁ hComp
  have hφ (d : Qubit) : φ₀ d ≠ 0 := by
    intro he
    have hp := (hPhase₀ d).1
    simp [he] at hp
  have hZ := r3_3B3_exterior_split_forces_ZNorm ctx H hH hDiag hNe hKern c₀ hCard hEq
    w hMem hPair g hg S hSplit u m₀ j₀ c n₀ hn₀ φ₀ ψ₀ hφ hRow₀ U hU L₀ hL₀
    (fun a b p => by simp [hu]) (fun a b p => by simp [hu,hj₀.1,hj₀.2])
  obtain ⟨d,A₀,A₁,hA₀,hA₁,hm₀,hm₁⟩ := r3_3B3_pairFixedA_computational_rows ctx w hMem
    u m₀ m₁ v hm hvu U J hU hJ hZ L₀ L₁ hComp hu hv
  exact r3_3B3_pairFixedA_step_siteA_exterior ctx H hH hDiag hNe hKern hEq hSlice w hMem g hg
    u (v₀ d) (v₁ d) (n₀ d) (n₁ d) m₀ m₁ j₀ j₁ (hv₀ d) (hv₁ d) (hn d) c d
    (φ₀ d) (φ₁ d) (ψ₀ d) (ψ₁ d) (hPhase₀ d).1 (hPhase₁ d).1 (hPhase₀ d).2 (hPhase₁ d).2
    (hRow₀ d) (hRow₁ d) A₀ A₁ (K₀ d) (K₁ d) hA₀ hA₁ (hK₀ d) (hK₁ d)
    hm₀ hm₁ (hCompetitor₀ d) (hCompetitor₁ d) (hFwd d) (hAdj d)

open private unitary_column_ne_zero from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Uncond

private theorem exterior_rectangle_weights (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (c : Qubit) (F : Qubit → CMatrix Qubit Qubit)
    (hF : ∀ e, (F e)ᴴ * F e = 1 ∧ F e * (F e)ᴴ = 1) :
    ∃ weight : Path → ℝ, (∀ q, 0 < weight q) ∧ (∑ q, weight q) = 1 ∧
      ∀ q : Path, (∑ i : Path, ∑ j : Path,
        star (colorFrame c i.1 q.1 * F q.1 i.2 q.2) * ctx.ω.matrix i j *
          (colorFrame c j.1 q.1 * F q.1 j.2 q.2)) = (weight q : ℂ) := by
  let D : CMatrix Qubit Qubit := ctx.ω.matrix.submatrix (fun b => (0,b)) (fun b => (0,b))
  let R (e : Qubit) := (F e)ᴴ * D * F e
  have hP : D.PosSemidef := ctx.ω.positive.submatrix _
  have hDet : IsUnit D.det := r3_3B3_equatorial_block_isUnit ctx hEq hSlice
  have hInjective := Matrix.mulVec_injective_iff_isUnit.mpr ((Matrix.isUnit_iff_isUnit_det D).mpr hDet)
  have hp (e f : Qubit) : 0 < R e f f := by
    let x : Qubit → ℂ := fun j => F e j f
    have he : R e f f = star x ⬝ᵥ (D *ᵥ x) := by
      simp only [R,Matrix.mul_apply,Matrix.conjTranspose_apply,dotProduct,Matrix.mulVec,
        Pi.star_apply,x,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    rw [he]
    apply lt_of_le_of_ne (hP.dotProduct_mulVec_nonneg x)
    intro hz
    have hn := (hP.dotProduct_mulVec_zero_iff x).mp hz.symm
    exact unitary_column_ne_zero (F e) (hF e).1 f (hInjective (hn.trans (Matrix.mulVec_zero D).symm))
  have hTrace : D.trace = (1 : ℂ) / 2 := by
    have h := ctx.ω.trace_one
    simp only [Matrix.trace,Matrix.diag_apply,Fintype.sum_prod_type,Fin.sum_univ_two] at h
    rw [← hEq 0 0,← hEq 1 1] at h
    simpa only [D,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Fin.sum_univ_two] using
      (show ctx.ω.matrix (0,0) (0,0) + ctx.ω.matrix (0,1) (0,1) = (1 : ℂ) / 2 by
        linear_combination h / 2)
  have hR (e : Qubit) : (R e).trace = (1 : ℂ) / 2 := by
    dsimp only [R]
    rw [Matrix.trace_mul_comm,← Matrix.mul_assoc,(hF e).2,Matrix.one_mul,hTrace]
  refine ⟨fun q => (R q.1 q.2 q.2).re,fun q => (Complex.pos_iff.mp (hp q.1 q.2)).1,?_,?_⟩
  · rw [Fintype.sum_prod_type]
    have ht (e : Qubit) : (∑ f, (R e f f).re) = (1 : ℝ) / 2 := by
      have h := congrArg Complex.re (hR e)
      simpa [Matrix.trace,Matrix.diag_apply,Complex.re_sum] using h
    simp_rw [ht]
    norm_num [Fin.sum_univ_two]
  · rintro ⟨e,f⟩
    have hr : R e f f = ((R e f f).re : ℂ) :=
      Complex.ext rfl (by simpa using (Complex.pos_iff.mp (hp e f)).2.symm)
    rw [← hr]
    fin_cases c <;> fin_cases e <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,R,D,colorFrame,Matrix.mul_apply,
        Matrix.conjTranspose_apply,hEq] <;> ring

/-- Two saturated paired-B tiles with aligned exterior split routes
form a four-label tile. Each old B frame is retained in one output
A color. This conclusion uses the forward and adjoint comparisons
on the new rectangle. -/
theorem r3_3B3_pairedB_exterior_rectangle (ctx : QuantumContext B)
    (hEq : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hSlice : (1 : CMatrix Qubit Qubit) ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix)
    (w : List (LocalLetter B)) (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (u : Qubit × B) (m n Q : Path → Qubit × B)
    (hm : Function.Injective m) (hn : Function.Injective n)
    (hQ : Function.Injective Q) (hQu : Q (0,0) = u)
    (c : Qubit) (F : Qubit → CMatrix Qubit Qubit)
    (hF : ∀ e, (F e)ᴴ * F e = 1 ∧ F e * (F e)ᴴ = 1)
    (L : Path → CMatrix Path Path) (hL : ∀ q, L q * (L q)ᴴ = 1)
    (hOld : ∀ (q : Path) (a b : Qubit) (k : Qubit × B) (r : Path),
      localCircuit w ((a,b),k) (r,Q q) = if k = m (q.1,0) then F q.1 b q.2 * L q (0,a) r
        else if k = m (q.1,1) then F q.1 b q.2 * L q (1,a) r else 0)
    (hOldSat : ∀ (p : Path) (t : Qubit × B), (∀ q, t ≠ Q q) →
      ∀ a b r, localCircuit w ((a,b),m p) (r,t) = 0)
    (φ ψ : Path → ℂ) (hφ : ∀ p, φ p * star (φ p) = 1) (hψ : ∀ p, ψ p * star (ψ p) = 1)
    (hRow : ∀ p : Path, Is3B3ASplitOutput g (n p) (m (0,p.1)) (m (1,p.1)) c p.2 (φ p) (ψ p))
    (hOut : ∀ k, (∀ p, k ≠ n p) → ∀ p a d, g (a,k) (d,m p) = 0)
    (hFwd : let V := localLiftA g * localCircuit w
      ∀ q q' : Path, q ≠ q' →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single (Q q) (Q q') 1) * Vᴴ) = 0)
    (hAdj : let V := localLiftA g * localCircuit w
      ∀ p p' : Path, p ≠ p' →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single (n p) (n p') 1) * V) = 0) :
    Is3B3T4AGen ctx (w ++ [.siteA g]) u := by
  let W := localCircuit w
  let V := localLiftA g * W
  let α (q p : Path) : ℂ := if q.1 = 0 then φ p else ψ p
  let Ξ (q : Path) := Matrix.diagonal (α q) * L q
  have hα (q p : Path) : α q p * star (α q p) = 1 := by
    by_cases h : q.1 = 0
    · simpa only [α,if_pos h] using hφ p
    · simpa only [α,if_neg h] using hψ p
  have hΞ (q : Path) : Ξ q * (Ξ q)ᴴ = 1 := by
    simp only [Ξ,Matrix.conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (L q),
      hL,Matrix.one_mul,Matrix.diagonal_conjTranspose,Matrix.diagonal_mul_diagonal]
    ext p p'
    by_cases hp : p = p'
    · subst p'
      simpa using hα q p
    · simp [hp]
  have col (q : Path) (e i d b : Qubit) (r : Path) :
      W ((d,b),m (e,i)) (r,Q q) = if e = q.1 then F q.1 b q.2 * L q (i,d) r else 0 := by
    have he (j : Qubit) : m (e,i) = m (q.1,j) ↔ e = q.1 ∧ i = j :=
      ⟨fun h => Prod.mk.inj (hm h), fun h => congrArg m (Prod.ext h.1 h.2)⟩
    by_cases h : e = q.1
    · have he' : m (q.1,1) ≠ m (q.1,0) := by
        intro hz
        exact one_ne_zero (congrArg Prod.snd (hm hz))
      fin_cases i <;> simp [W,hOld,h,he']
    · simp [W,hOld,he,h]
  have hIn (q p : Path) (a b : Qubit) (r : Path) :
      V ((a,b),n p) (r,Q q) = colorFrame c a q.1 * F q.1 b q.2 * Ξ q p r := by
    change (localLiftA g * W) ((a,b),n p) (r,Q q) = _
    dsimp only [Ξ]
    rw [siteA_split_selected_entry W g (n p) (m (0,p.1)) (m (1,p.1)) c p.2 (φ p) (ψ p)
      (hRow p), col,col,Matrix.diagonal_mul]
    rcases q with ⟨e,f⟩
    have ha' : a = 1-c ↔ a ≠ c := by fin_cases a <;> fin_cases c <;> decide
    have hc : c ≠ 1-c := by fin_cases c <;> decide
    fin_cases e <;> by_cases ha : a = c <;> simp [colorFrame,ha,ha',α,hc] <;> ring
  have hOut' (q : Path) (k : Qubit × B) (hk : ∀ p, k ≠ n p) (a b : Qubit) (r : Path) :
      V ((a,b),k) (r,Q q) = 0 := by
    change (localLiftA g * W) ((a,b),k) (r,Q q) = 0
    rw [siteA_product_entry]
    apply Finset.sum_eq_zero
    intro d _
    apply Finset.sum_eq_zero
    intro j _
    by_cases h₀ : j = m (q.1,0)
    · subst j
      rw [hOut k hk (q.1,0) a d,zero_mul]
    · by_cases h₁ : j = m (q.1,1)
      · subst j
        rw [hOut k hk (q.1,1) a d,zero_mul]
      · simp [W,hOld,h₀,h₁]
  have hSat (p : Path) (t : Qubit × B) (ht : ∀ q, t ≠ Q q) : columnBlock V (n p) t = 0 := by
    apply columnBlock_eq_zero_of_entries
    rintro ⟨a,b⟩ r
    change (localLiftA g * W) ((a,b),n p) (r,t) = 0
    rw [siteA_split_selected_entry W g (n p) (m (0,p.1)) (m (1,p.1)) c p.2 (φ p) (ψ p) (hRow p)]
    simp [W,hOldSat _ t ht]
  have hCircuit : localCircuit (w ++ [.siteA g]) = V := by
    simp only [V,W,localCircuit_append,localCircuit,LocalLetter.toMatrix,Matrix.one_mul]
  obtain ⟨weight,hPos,hSum,hWeight⟩ := exterior_rectangle_weights ctx hEq hSlice c F hF
  exact r3_3B3_T4AGen_of_rectangular_cross_responses ctx _ u n Q hn hQ hQu
    (colorFrame c) (colorFrame_unitary c) F hF Ξ hΞ
    (by rw [hCircuit]; exact hIn) (by rw [hCircuit]; exact hOut') (by rw [hCircuit]; exact hSat)
    weight hPos hSum hWeight (by rw [hCircuit]; exact hFwd) (by rw [hCircuit]; exact hAdj)

/-- The paired column table with the two old mediator labels specified. -/
def Is3B3PairFixedAOn (ctx : QuantumContext B) (w : List (LocalLetter B))
    (u m₀ m₁ : Qubit × B) : Prop :=
  ∃ (v : Qubit × B) (U J : CMatrix Qubit Qubit) (L₀ L₁ : CMatrix Qubit Path),
    m₀ ≠ m₁ ∧ v ≠ u ∧ Uᴴ * U = 1 ∧ Jᴴ * J = 1 ∧
    L₀ᴴ * L₀ + L₁ᴴ * L₁ = 1 ∧ L₀ * ctx.ω.matrix * L₀ᴴ = L₁ * ctx.ω.matrix * L₁ᴴ ∧
    (∀ a b k p, localCircuit w ((a,b),k) (p,u) = if k = m₀ then U a 0 * L₀ b p
      else if k = m₁ then U a 0 * L₁ b p else 0) ∧
    (∀ a b k p, localCircuit w ((a,b),k) (p,v) = if k = m₀ then U a 1 * (J * L₀) b p
      else if k = m₁ then -(U a 1 * (J * L₁) b p) else 0)

/-- The two support labels of a paired column are the two inputs of a
single split pair. The column and row tables use the same output labels. -/
def Is3B3InternalSplitColumnA (ctx : QuantumContext B) (w : List (LocalLetter B))
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (u : Qubit × B) : Prop :=
  ∃ (m₀ m₁ : Qubit × B) (c : Qubit) (n : Qubit → Qubit × B) (φ ψ : Qubit → ℂ),
    Function.Injective n ∧
    (∀ d, φ d * star (φ d) = 1 ∧ ψ d * star (ψ d) = 1) ∧
    star (ψ 1) * φ 1 = -(star (ψ 0) * φ 0) ∧
    (∀ a k d, g (a,k) (d,m₀) = if a = c ∧ k = n d then φ d else 0) ∧
    (∀ a k d, g (a,k) (d,m₁) = if a = 1-c ∧ k = n d then ψ d else 0) ∧
    (∀ d, Is3B3ASplitOutput g (n d) m₀ m₁ c d (φ d) (ψ d)) ∧
    (Is3B3PairFixedAOn ctx w u m₀ m₁ ∨
      Is3B3PairFixedAOn ctx.swap (w.map LocalLetter.swap) u m₀ m₁)

/-- Pinching on a genuine split after a mixed paired prefix. -/
def Is3B3MixedSplitPinchingA (ctx : QuantumContext B) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let V := localLiftA g * localCircuit w
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) ∧
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0)

/-- The residual column reconstructions, given the two pinching equations.
Type 1 inputs and paired inputs on one internal split pair are covered by
the preceding transition theorems. -/
def Is3B3ResidualSplitColumnsA (ctx : QuantumContext B) : Prop :=
  ∀ w : List (LocalLetter B), Is3B3LegalWord ctx w → Is3B3PairWord ctx w →
    (¬ ∀ u, Is3B3T1 ctx w u) →
    ∀ g, localLiftA g ∈ ctx.G → (¬ IsR3SplitOrLocal g ∅) →
      ∀ S, IsR3SplitOrLocal g S →
      let V := localLiftA g * localCircuit w
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (V * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * Vᴴ) = 0) →
      (∀ i j : Qubit × B, i ≠ j →
        partialTraceRight (Vᴴ * (ctx.ω.matrix ⊗ₖ Matrix.single i j 1) * V) = 0) →
      ∀ u, ¬ Is3B3T1 ctx w u → ¬ Is3B3InternalSplitColumnA ctx w g u →
        Is3B3T1 ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedA ctx (w ++ [.siteA g]) u ∨
        Is3B3PairFixedB ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx (w ++ [.siteA g]) u ∨
        Is3B3T4AGen ctx.swap ((w ++ [LocalLetter.siteA g]).map LocalLetter.swap) u

/-- The mixed split step follows from global pinching and the residual
column reconstructions. Internal paired splits and Type 1 transitions
are discharged using just their local comparisons. -/
theorem r3_3B3_mixed_split_closedA_of_pinching_and_residual (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hPinch : Is3B3MixedSplitPinchingA ctx)
    (hResidual : Is3B3ResidualSplitColumnsA ctx) :
    Is3B3MixedSplitClosedA ctx := by
  intro w hLegal hPair hMixed g hg hSplit S hS u
  obtain ⟨hFwd,hAdj⟩ := hPinch w hLegal hPair hMixed g hg hSplit S hS
  by_cases hType : Is3B3T1 ctx w u
  · have h := r3_3B3_siteA_step_type1_of_adjoint ctx H hH hDiag hNe hKern
      hEqA ((hSliceB 1).mpr (by simp)) w hLegal.1 hPair u hType g hg S hS hAdj
    exact h.elim Or.inl (fun h' => Or.inr (Or.inl h'))
  by_cases hInt : Is3B3InternalSplitColumnA ctx w g u
  · obtain ⟨m₀,m₁,c,n,φ,ψ,hn,hPhase,hOpp,h₀,h₁,hRow,hData⟩ := hInt
    have hn' : n 0 ≠ n 1 := fun he => zero_ne_one (hn he)
    rcases hData with h | h
    · obtain ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,hEq,hu,hv⟩ := h
      refine Or.inl (r3_3B3_internal_split_type1_of_forward ctx
        (finrank_of_equatorial_slice _ hSliceA) hEqA hEqB w g ?_ u v m₀ m₁ hm U J hU hJ
        L₀ L₁ hComp hEq hu hv c n hn φ ψ (fun d => (hPhase d).1) (fun d => (hPhase d).2)
        hOpp h₀ h₁ (hFwd u v hvu.symm))
      intro l hl
      rcases List.mem_append.mp hl with hl | hl
      · exact hLegal.1 l hl
      · rw [List.mem_singleton.mp hl]
        exact hg
    · obtain ⟨v,U,J,L₀,L₁,hm,hvu,hU,hJ,hComp,_,hu,hv⟩ := h
      exact Or.inr (Or.inr (Or.inl (r3_3B3_pairFixedB_siteA_internal_split
        ctx H hH hDiag hNe hKern c₀ hCard hEqA w hLegal.1 hPair g hg u v m₀ m₁ hm hvu
        U J hU hJ L₀ L₁ hComp hu hv c n hn' φ ψ hPhase hRow (hAdj (n 0) (n 1) hn'))))
  · exact hResidual w hLegal hPair hMixed g hg hSplit S hS hFwd hAdj u hType hInt

/-- Full Class 3B dispatch from the remaining pinching and reconstruction
obligations on the two site orientations. -/
theorem r3_3B_full_word_ppt_of_pinching_and_residual (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (c₀ : GraphComp H hH) (hCard : 3 ≤ (compSet H hH c₀).card)
    (hEqA : ∀ b b' : Qubit, ctx.ω.matrix (0,b) (0,b') = ctx.ω.matrix (1,b) (1,b'))
    (hEqB : ∀ a a' : Qubit, ctx.ω.matrix (a,0) (a',0) = ctx.ω.matrix (a,1) (a',1))
    (hSliceA : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hSliceB : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0)
    (hPinchA : Is3B3MixedSplitPinchingA ctx) (hPinchB : Is3B3MixedSplitPinchingA ctx.swap)
    (hResidualA : Is3B3ResidualSplitColumnsA ctx) (hResidualB : Is3B3ResidualSplitColumnsA ctx.swap)
    (w : List (LocalLetter B)) (hLegal : Is3B3LegalWord ctx w)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose (partialTraceRight
      (localCircuit w * (ctx.ω.matrix ⊗ₖ ρ) * (localCircuit w)ᴴ))).PosSemidef := by
  have hSwap : ctx.swap.swap = ctx := by cases ctx; rfl
  have hSliceA' : ∀ Y : CMatrix Qubit Qubit, Y ∈ sliceSubspaceA_r3 ctx.swap.swap.ω.matrix ↔
      Y 0 0 + ((-1 : ℝ) : ℂ) * Y 1 1 = 0 := by
    rw [hSwap]
    exact hSliceA
  exact r3_3B_full_word_ppt_of_mixed_split_steps ctx H hH hDiag hNe hKern c₀ hCard
    hEqA hEqB hSliceA hSliceB
    (r3_3B3_mixed_split_closedA_of_pinching_and_residual ctx H hH hDiag hNe hKern c₀ hCard
      hEqA hEqB hSliceA hSliceB hPinchA hResidualA)
    (r3_3B3_mixed_split_closedA_of_pinching_and_residual ctx.swap H hH hDiag hNe
      (fun X => (r3_3B3_shadowKernel_swap ctx X).trans (hKern X)) c₀ hCard
      hEqB hEqA hSliceB hSliceA' hPinchB hResidualB) w hLegal ρ hρ

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2R3Master
