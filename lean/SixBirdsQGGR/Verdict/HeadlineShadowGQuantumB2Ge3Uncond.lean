import SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll

noncomputable section
set_option autoImplicit false
open scoped BigOperators Matrix MatrixOrder Kronecker ComplexOrder Classical

namespace SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Uncond

open FrozenCarrier Semantics ConcreteSemantics Mediation Process
open HeadlineShadowGDecision
open FixedMediatorWords hiding Qubit
open HeadlineShadowGQuantumContext HeadlineShadowGQFTExclusion
open HeadlineShadowGQuantumB2GraphDispatch HeadlineShadowGQuantumB2R12ClockedGraphs
open HeadlineShadowGQuantumB2FourVertexCore HeadlineShadowGQuantumB2FourVertexClose
open HeadlineShadowGQuantumB2Ge3FinalMaster HeadlineShadowGQuantumB2Ge3CompleteAll

open private passive_edge_probe_rays passive_grams_of_one_scalar_column
  diagonal_mul_unit_eq_zero_iff matrix_adj_isUnit_of_isUnit
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll
open private passive_edge_probe_factorization ctx_matter_matUnit_edge_ratio unit_scaled_vec_projectors
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

private theorem card_le_of_orthogonal_columns {I J : Type*}
    [Fintype I] [Fintype J] (A : Matrix I J ℂ)
    (hOrth : ∀ i j, i ≠ j → ∑ k, star (A k i) * A k j = 0)
    (hNe : ∀ j, ∃ i, A i j ≠ 0) :
    Fintype.card J ≤ Fintype.card I := by
  classical
  let d (j : J) := ∑ k, star (A k j) * A k j
  have hd (j : J) : d j ≠ 0 := by
    obtain ⟨i, hi⟩ := hNe j
    exact fun he => hi (congrFun (dotProduct_star_self_eq_zero.mp he) i)
  have hGram : Aᴴ * A = Matrix.diagonal d := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [d, Matrix.mul_apply]
    · simpa [Matrix.mul_apply, hij] using hOrth i j hij
  have hInj : Function.Injective A.mulVec := by
    intro x y he
    have hh := congrArg Aᴴ.mulVec he
    simp only [Matrix.mulVec_mulVec, hGram] at hh
    exact funext fun j => mul_left_cancel₀ (hd j) (by
      simpa only [Matrix.mulVec_diagonal] using congrFun hh j)
  simpa only [Module.finrank_fintype_fun_eq_card] using
    A.mulVecLin.finrank_le_finrank_of_injective hInj

/-- Independent fibres whose neighbours all lie in a disjoint set are
bounded in number by that set when the edge pattern comes from a unitary. -/
private theorem card_neighbours_of_unitary {M : Type*} [Fintype M] [DecidableEq M]
    (F : CMatrix M M) (hF : Fᴴ * F = 1) (C D : M → Prop)
    (hSupport : ∀ i j, D j → i ≠ j → ¬ C i → F i j = 0)
    (hNeighbour : ∀ j, D j → ∃ i, i ≠ j ∧ F i j ≠ 0) :
    Fintype.card {j // D j} ≤ Fintype.card {i // C i} := by
  classical
  let A : Matrix {i // C i} {j // D j} ℂ := F.submatrix Subtype.val Subtype.val
  apply card_le_of_orthogonal_columns A
  · intro i j hij
    have hne : i.val ≠ j.val := fun he => hij (Subtype.ext he)
    have hZero (k : M) (hk : ¬ C k) : star (F k i.val) * F k j.val = 0 := by
      by_cases he : k = i.val
      · rw [hSupport k j.val j.property (he.trans_ne hne) hk, mul_zero]
      · rw [hSupport k i.val i.property he hk, star_zero, zero_mul]
    calc
      _ = ∑ k : M, star (F k i.val) * F k j.val := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ C]
        rw [Finset.sum_eq_zero (fun k hk => hZero k (Finset.mem_filter.mp hk).2), add_zero]
        exact (Finset.sum_subtype (Finset.univ.filter C)
          (fun k => by simp) (fun k => star (F k i.val) * F k j.val)).symm
      _ = (Fᴴ * F) i.val j.val := rfl
      _ = 0 := by rw [hF, Matrix.one_apply_ne hne]
  · intro j
    obtain ⟨i, hne, hi⟩ := hNeighbour j j.property
    have hc : C i := by
      by_contra hn
      exact hi (hSupport i j j.property hne hn)
    exact ⟨⟨i, hc⟩, hi⟩

private theorem passive_ray_mass {M : Type*} [Fintype M] [DecidableEq M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : g * gᴴ = 1)
    (V : Qubit → CMatrix M M) (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → M → Qubit → ℂ)
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (v : Qubit → ℂ) (hv : ∑ r, star (v r) * v r = 1) :
    ∑ i : M, ∑ q : Qubit, ‖∑ r, star (v r) * u q i r‖ ^ 2 = (Fintype.card M : ℝ) := by
  classical
  let P : Matrix (Unit × M) (Qubit × M) ℂ :=
    Matrix.of (fun (_ : Unit) r => star (v r)) ⊗ₖ (1 : CMatrix M M)
  have hP : P * Pᴴ = 1 := by
    change (_ ⊗ₖ _) * (_ ⊗ₖ _)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
      Matrix.conjTranspose_one, Matrix.mul_one]
    have h : Matrix.of (fun (_ : Unit) r => star (v r)) *
        (Matrix.of (fun (_ : Unit) r => star (v r)))ᴴ = 1 := by
      ext ⟨⟩ ⟨⟩
      simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
        star_star, Matrix.one_apply_eq] using hv
    rw [h, Matrix.one_kronecker_one]
  have hGram : (P * g) * (P * g)ᴴ = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g, hg, Matrix.one_mul, hP]
  let x (q : Qubit) (i : M) := ∑ r, star (v r) * u q i r
  have hEntry (m i : M) (q : Qubit) : (P * g) ((),m) (q,i) = V q m i * x q i := by
    have hG (r : Qubit) : g (r,m) (q,i) = V q m i * u q i r := by
      change gBlk g r q m i = _
      rw [hBlk, Matrix.mul_diagonal]
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, P, Matrix.kroneckerMap_apply,
      Matrix.of_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul,
      x, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro r _
    rw [Finset.sum_eq_single m]
    · simp [hG]
      ring
    · intro i _ hi
      simp [hi.symm]
    · simp
  have hRow (m : M) : ∑ q : Qubit, ∑ i : M, (‖V q m i‖ ^ 2 * ‖x q i‖ ^ 2) = 1 := by
    have he := congrArg Complex.re (congrFun (congrFun hGram ((),m)) ((),m))
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      hEntry, Matrix.one_apply_eq, Complex.one_re, Complex.re_sum, Complex.star_def,
      Complex.mul_conj, Complex.ofReal_re, ← Complex.sq_norm, norm_mul, mul_pow] using he
  have hCol (q : Qubit) (i : M) : ∑ m : M, ‖V q m i‖ ^ 2 = 1 := by
    have he := congrArg Complex.re (congrFun (congrFun (hV q) i) i)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      Complex.one_re, Complex.re_sum, Complex.star_def, Complex.conj_mul',
      ← Complex.ofReal_pow, Complex.ofReal_re, ← Complex.sq_norm] using he
  calc
    _ = ∑ q : Qubit, ∑ i : M, ‖x q i‖ ^ 2 := Finset.sum_comm
    _ = ∑ q : Qubit, ∑ i : M, ∑ m : M, (‖V q m i‖ ^ 2 * ‖x q i‖ ^ 2) := by
      simp only [← Finset.sum_mul, hCol, one_mul]
    _ = ∑ q : Qubit, ∑ m : M, ∑ i : M, (‖V q m i‖ ^ 2 * ‖x q i‖ ^ 2) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ m : M, ∑ q : Qubit, ∑ i : M, (‖V q m i‖ ^ 2 * ‖x q i‖ ^ 2) := Finset.sum_comm
    _ = _ := by simp [hRow]

private theorem mass_of_ray_match (v u : Qubit → ℂ)
    (hv : ∑ r, star (v r) * v r = 1) (hu : ∑ r, ‖u r‖ ^ 2 = 1)
    (z : ℂ) (hz : u = z • v) :
    ‖∑ r, star (v r) * u r‖ ^ 2 = 1 := by
  have hv' : ∑ r, ‖v r‖ ^ 2 = 1 := by
    simpa only [Complex.re_sum, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      ← Complex.sq_norm, Complex.one_re] using congrArg Complex.re hv
  have hz' : ‖z‖ ^ 2 = 1 := by
    rw [hz] at hu
    simpa only [Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, ← Finset.mul_sum, hv',
      mul_one] using hu
  rw [hz]
  have hTerm (r : Qubit) : star (v r) * (z • v) r = z * (star (v r) * v r) := by
    change star (v r) * (z * v r) = _
    ring
  simp only [hTerm, ← Finset.mul_sum, hv, mul_one, hz']

private theorem spanning_of_nonzero_probe_on_unitary_support
    {B : Type} [Fintype B] [DecidableEq B]
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (F : CMatrix (Qubit × B) (Qubit × B)) (hF : Fᴴ * F = 1)
    (hSupport : ∀ i j, i ≠ j → (F i j ≠ 0 ↔ H i j ≠ 0))
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : g * gᴴ = 1)
    (V : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → (Qubit × B) → Qubit → ℂ)
    (hNorm : ∀ q i, ∑ r, ‖u q i r‖ ^ 2 = 1)
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (E : (Qubit × B) → (Qubit × B) → CMatrix Qubit Qubit)
    (K : Qubit → CMatrix (Qubit × B) (Qubit × B))
    (hFactor : ∀ i j, E i j =
      Matrix.of (fun r q => u q j r) * Matrix.diagonal (fun q => K q i j) *
        (Matrix.of (fun r q => u q i r))ᴴ)
    (hRef : ∀ i j, H i j ≠ 0 → E i j = (H i j / H a b) • E a b)
    (hE : E a b ≠ 0) :
    ∀ i, IsUnit (Matrix.of (fun r q : Qubit => u q i r)) := by
  classical
  let M := Qubit × B
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  intro c
  by_contra hc
  obtain ⟨v₀, _, hCollapse, hEdge⟩ :=
    passive_edge_probe_rays H hH hDiag hConn a b hab E u K hNorm hFactor hRef hE c hc
  let v := u 0 c
  have hv : ∑ r, star (v r) * v r = 1 := by
    simp only [v, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, hNorm, Complex.ofReal_one]
  obtain ⟨z, hz, hv₀⟩ := hCollapse c hc 0
  let C (i : M) : Prop := ¬ IsUnit (U i)
  let Match (i : M) (q : Qubit) : Prop := ∃ x : ℂ, u q i = x • v
  let D (i : M) : Prop := ∀ q, ¬ Match i q
  letI : DecidablePred C := Classical.decPred C
  letI : DecidablePred D := Classical.decPred D
  have hMatch (i : M) (q : Qubit) (x : ℂ) (hx : u q i = x • v₀) : Match i q := by
    refine ⟨x * z⁻¹, ?_⟩
    change u q i = (x * z⁻¹) • u 0 c
    rw [hx, hv₀, smul_smul, mul_assoc, inv_mul_cancel₀ hz, mul_one]
  have hCMatch (i : M) (hi : C i) (q : Qubit) : Match i q := by
    obtain ⟨x, _, hx⟩ := hCollapse i hi q
    exact hMatch i q x hx
  have hDSpan (i : M) (hi : D i) : IsUnit (U i) := by
    by_contra hn
    exact hi 0 (hCMatch i hn 0)
  have hDC : Fintype.card {i // D i} ≤ Fintype.card {i // C i} := by
    apply card_neighbours_of_unitary F hF C D
    · intro i j hj hij hi
      by_contra hne
      obtain ⟨q, _, hq⟩ := hEdge i j ((hSupport i j hij).mp hne) (not_not.mp hi) (hDSpan j hj)
      obtain ⟨x, _, hx⟩ := hq
      exact hj q (hMatch j q x hx)
    · intro j _
      have hNeighbor : ∃ i, H i j ≠ 0 := by
        induction hConn b j with
        | refl => exact ⟨a, hab⟩
        | tail _ he _ => exact ⟨_, he.2⟩
      obtain ⟨i, hi⟩ := hNeighbor
      have hne : i ≠ j := fun he => hi (he ▸ hDiag j)
      exact ⟨i, hne, (hSupport i j hne).mpr hi⟩
  let mass (i : M) := ∑ q : Qubit, ‖∑ r, star (v r) * u q i r‖ ^ 2
  have hTotal : ∑ i : M, mass i = (Fintype.card M : ℝ) := passive_ray_mass g hg V hV u hBlk v hv
  have hMassC (i : M) (hi : C i) : mass i = 2 := by
    have hh (q : Qubit) : ‖∑ r, star (v r) * u q i r‖ ^ 2 = 1 := by
      obtain ⟨x, hx⟩ := hCMatch i hi q
      exact mass_of_ray_match v (u q i) hv (hNorm q i) x hx
    change (∑ q : Qubit, ‖∑ r, star (v r) * u q i r‖ ^ 2) = 2
    rw [Fin.sum_univ_two, hh 0, hh 1]
    norm_num
  have hPos (i : M) (hi : D i) : 0 < mass i := by
    have hNonzero : ∃ q, ∑ r, star (v r) * u q i r ≠ 0 := by
      by_contra! hZero
      have hVec : (U i)ᴴ *ᵥ v = 0 := by
        funext q
        have he := congrArg star (hZero q)
        simpa only [star_sum, star_mul', star_star, star_zero, Matrix.mulVec, dotProduct,
          Matrix.conjTranspose_apply, U, Matrix.of_apply, Pi.zero_apply, mul_comm] using he
      have hAdj : IsUnit (U i)ᴴ := by
        rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_conjTranspose, isUnit_iff_ne_zero]
        exact star_ne_zero.mpr (isUnit_iff_ne_zero.mp
          ((Matrix.isUnit_iff_isUnit_det _).mp (hDSpan i hi)))
      have hz : v = 0 := Matrix.mulVec_injective_of_isUnit hAdj (hVec.trans (Matrix.mulVec_zero _).symm)
      simp [hz] at hv
    obtain ⟨q, hq⟩ := hNonzero
    apply lt_of_lt_of_le (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hq))
    exact Finset.single_le_sum (f := fun q => ‖∑ r, star (v r) * u q i r‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
  have hLo (i : M) : (1 : ℝ) + (if C i then 1 else 0) ≤ mass i + (if D i then 1 else 0) := by
    by_cases hi : C i
    · have hn : ¬ D i := fun hd => hd 0 (hCMatch i hi 0)
      norm_num [hi, hn, hMassC i hi]
    by_cases hd : D i
    · simpa only [hi, hd, if_false, if_true, add_zero, le_add_iff_nonneg_left] using (hPos i hd).le
    obtain ⟨q, x, hx⟩ : ∃ q x, u q i = x • v := by
      by_contra hno
      exact hd (fun q ⟨x, hx⟩ => hno ⟨q, x, hx⟩)
    have he := mass_of_ray_match v (u q i) hv (hNorm q i) x hx
    have hb := Finset.single_le_sum (f := fun q => ‖∑ r, star (v r) * u q i r‖ ^ 2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ q)
    simpa only [hi, hd, if_false, add_zero, he] using hb
  have hCount (P : M → Prop) [DecidablePred P] :
      (∑ i : M, if P i then (1 : ℝ) else 0) = Fintype.card {i // P i} := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, Fintype.card_subtype]
  have hSumLo := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hLo i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hTotal, add_le_add_iff_left] at hSumLo
  rw [hCount C, hCount D] at hSumLo
  have hDNonempty : Nonempty {i // D i} := by
    have hcPos : 0 < Fintype.card {i // C i} := Fintype.card_pos_iff.mpr ⟨⟨c, hc⟩⟩
    exact Fintype.card_pos_iff.mp (hcPos.trans_le (by exact_mod_cast hSumLo))
  obtain ⟨i, hi⟩ := hDNonempty
  have hn : ¬ C i := fun h => hi 0 (hCMatch i h 0)
  have hStrict : (1 : ℝ) + (if C i then 1 else 0) < mass i + (if D i then 1 else 0) := by
    simpa only [hn, hi, if_false, if_true, add_zero, lt_add_iff_pos_left] using hPos i hi
  have hSumLt := Finset.sum_lt_sum (fun j (_ : j ∈ Finset.univ) => hLo j)
    ⟨i, Finset.mem_univ i, hStrict⟩
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, hTotal, add_lt_add_iff_left] at hSumLt
  rw [hCount C, hCount D] at hSumLt
  exact (not_lt_of_ge (by exact_mod_cast hDC : (Fintype.card {j // D j} : ℝ) ≤
    Fintype.card {j // C j})) hSumLt

variable {B : Type} [Fintype B] [DecidableEq B] [Nonempty B]

open HeadlineShadowGQuantumB2ShiftedAndR2Close (gBlk_conjTranspose)

/-- A nonzero opposite-site block forces every passive fibre to span when
the shadow edges are the off-diagonal support of a shifted Hermitian
involution. The proof does not require a bound on the mediator dimension. -/
theorem ctx_shifted_nonzero_probe_forces_all_spanning
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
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
  let M := Qubit × B
  let F := Matrix.diagonal d + γ • H
  let W := localLiftB h * localLiftA g
  let E (i j : M) : CMatrix Qubit Qubit :=
    (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
      (fun r => (r,rB)) (fun s => (s,sB))
  let K (q : Qubit) := (V q)ᴴ *
    (∑ p : Qubit, (w (q,p) : ℂ) • ((gBlk h sB p)ᴴ * gBlk h rB p)) * V q
  have hW := ctx.hG_mul _ hh _ hg
  have hu := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
  have hUnit : Fᴴ * F = 1 := by rw [show Fᴴ = F from hF.eq]; exact hSq
  have hSupport (i j : M) (hij : i ≠ j) : F i j ≠ 0 ↔ H i j ≠ 0 := by
    simp [F, Matrix.diagonal_apply_ne _ hij, Matrix.smul_apply, smul_eq_mul, hγ]
  have hFactor (i j : M) : E i j =
      Matrix.of (fun r q => u q j r) * Matrix.diagonal (fun q => K q i j) *
        (Matrix.of (fun r q => u q i r))ᴴ := by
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
  exact spanning_of_nonzero_probe_on_unitary_support H hH hDiag hConn F hUnit hSupport
    a b hab g (mul_eq_one_comm.mp hu) V hV u hNorm hBlk E K hFactor hRef hProbe

private theorem distance_two_constant_of_nonbipartite
    {M X : Type*} (H : CMatrix M M) (hH : H.IsHermitian)
    (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : M → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (f : M → X) (hTwo : ∀ i j k, graphAdj H i j → graphAdj H i k → f j = f k) :
    ∀ i j, f i = f j := by
  classical
  have hEdge (i j : M) (he : graphAdj H i j) : f i = f j := by
    by_contra hn
    apply hOdd
    let P (i₀ : M) :=
      (f i₀ = f i ∧ ∀ k, graphAdj H i₀ k → f k = f j) ∨
        (f i₀ = f j ∧ ∀ k, graphAdj H i₀ k → f k = f i)
    have hP (k : M) : P k := by
      induction hConn i k with
      | refl => exact Or.inl ⟨rfl, fun _ hk => hTwo i _ j hk he⟩
      | @tail u v _ huv ih =>
        have hs := graphAdj_symm H hH huv
        rcases ih with ⟨hu, hn'⟩ | ⟨hu, hn'⟩
        · exact Or.inr ⟨hn' v huv, fun k hk => (hTwo v k u hk hs).trans hu⟩
        · exact Or.inl ⟨hn' v huv, fun k hk => (hTwo v k u hk hs).trans hu⟩
    refine ⟨fun k => decide (f k = f i), ?_⟩
    intro x y hxy
    rcases hP x with ⟨hx, hnext⟩ | ⟨hx, hnext⟩
    · simp [hx, hnext y hxy, (Ne.symm hn)]
    · simp [hx, hnext y hxy, (Ne.symm hn)]
  intro i j
  induction hConn i j with
  | refl => rfl
  | tail _ he ih => exact ih.trans (hEdge _ _ he)

private theorem scalar_column_of_spanning_probe
    {M : Type*} [Fintype M] [DecidableEq M]
    (H : CMatrix M M) (hH : H.IsHermitian)
    (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : M → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (a b : M) (hab : H a b ≠ 0)
    (V : Qubit → CMatrix M M) (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → M → Qubit → ℂ) (hNorm : ∀ q i, ∑ r, ‖u q i r‖ ^ 2 = 1)
    (g : CMatrix (Qubit × M) (Qubit × M))
    (hBlk : ∀ q r, gBlk g r q = V q * Matrix.diagonal (fun i => u q i r))
    (E : M → M → CMatrix Qubit Qubit) (K : Qubit → CMatrix M M)
    (hSpan : ∀ i, IsUnit (Matrix.of (fun r q : Qubit => u q i r)))
    (hFactor : ∀ i j, E i j =
      Matrix.of (fun r q => u q j r) * Matrix.diagonal (fun q => K q i j) *
        (Matrix.of (fun r q => u q i r))ᴴ)
    (hRef : ∀ i j, H i j ≠ 0 → E i j = (H i j / H a b) • E a b)
    (hProbe : E a b ≠ 0) :
    ∃ q : Qubit, ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  let D (i j : M) := Matrix.diagonal (fun q => K q i j)
  change ∀ i j, E i j = U j * D i j * (U i)ᴴ at hFactor
  have hAdj (i : M) : IsUnit (U i)ᴴ := matrix_adj_isUnit_of_isUnit (hSpan i)
  have hRatio (i j k l : M) (hij : H i j ≠ 0) (hkl : H k l ≠ 0) :
      H k l • E i j = H i j • E k l := by
    rw [hRef i j hij, hRef k l hkl, smul_smul, smul_smul]
    congr 1
    ring
  have hTarget (q : Qubit) (i k j : M) (hij : H i j ≠ 0)
      (hkj : H k j ≠ 0) : K q i j = 0 ↔ K q k j = 0 := by
    have he := hRatio i j k j hij hkj
    rw [hFactor, hFactor] at he
    simp only [Matrix.mul_assoc, ← Matrix.mul_smul] at he
    have he' := (hSpan j).mul_left_cancel he
    have hRow (C : CMatrix Qubit Qubit) (z : ℂ) (hz : z ≠ 0)
        (t : M) (hC : IsUnit C) :
        (∀ s, (z • (D t j * C)) q s = 0) ↔ K q t j = 0 := by
      simpa only [Matrix.smul_apply, smul_eq_mul, mul_eq_zero, hz, false_or] using
        diagonal_mul_unit_eq_zero_iff (fun v => K v t j) C hC q
    rw [← hRow (U i)ᴴ (H k j) hkj i (hAdj i), ← hRow (U k)ᴴ (H i j) hij k (hAdj k)]
    apply Iff.of_eq
    simpa only [Matrix.mul_smul] using
      congrArg (fun A : CMatrix Qubit Qubit => ∀ s, A q s = 0) he'
  obtain ⟨q, hq⟩ : ∃ q, K q a b ≠ 0 := by
    by_contra! he
    apply hProbe
    rw [hFactor]
    simp [D,he]
  let S (j : M) : Prop := ∃ i, H i j ≠ 0 ∧ K q i j ≠ 0
  have hS (i j : M) (hij : H i j ≠ 0) : S j ↔ K q i j ≠ 0 := by
    constructor
    · rintro ⟨k,hkj,hK⟩
      exact (hTarget q k i j hkj hij).not.mp hK
    · exact fun h => ⟨i,hij,h⟩
  have hEntry (i j k : M) (hij : H i j ≠ 0) (hik : H i k ≠ 0) (r : Qubit) :
      (H i k * K q i j) * u q j r = (H i j * K q i k) * u q k r := by
    have he := hRatio i j i k hij hik
    rw [hFactor i j, hFactor i k] at he
    simp only [← Matrix.smul_mul] at he
    have he' := congrFun (congrFun ((hAdj i).mul_right_cancel he) r) q
    simp only [U, D, Matrix.smul_apply, Matrix.mul_diagonal, Matrix.of_apply, smul_eq_mul] at he'
    linear_combination he'
  have hSLocal (i j k : M) (hij : graphAdj H i j) (hik : graphAdj H i k) : S j = S k := by
    apply propext
    rw [hS i j hij.2, hS i k hik.2]
    have move (l m : M) (hil : H i l ≠ 0) (him : H i m ≠ 0)
        (hl : K q i l ≠ 0) : K q i m ≠ 0 := by
      intro hm
      have hz (r : Qubit) : u q l r = 0 := by
        have he := hEntry i l m hil him r
        rw [hm, mul_zero, zero_mul] at he
        exact (mul_eq_zero.mp he).resolve_left (mul_ne_zero him hl)
      simpa [hz] using hNorm q l
    exact ⟨move j k hij.2 hik.2, move k j hik.2 hij.2⟩
  have hAll (i j : M) (hij : H i j ≠ 0) : K q i j ≠ 0 := by
    have he := distance_two_constant_of_nonbipartite H hH hConn hOdd S hSLocal b j
    exact (hS i j hij).mp (he ▸ (show S b from ⟨a, hab, hq⟩))
  refine ⟨q, fun r s => ?_⟩
  let f (i : M) := star (u q i r) * u q i s
  have hConst : ∀ i j, f i = f j := by
    apply distance_two_constant_of_nonbipartite H hH hConn hOdd
    intro i j k hij hik
    exact unit_scaled_vec_projectors (u q j) (u q k) _ _
      (mul_ne_zero hik.2 (hAll i j hij.2)) (hNorm q j) (hNorm q k)
      (hEntry i j k hij.2 hik.2) r s
  refine ⟨f a, ?_⟩
  rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V q)ᴴ (V q), hV q, one_mul,
    Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [f, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one, Pi.mul_apply, Pi.star_apply] using hConst i a
  · simp [he]

/-- On a connected non-bipartite shifted shadow of arbitrary finite
dimension, a nonzero opposite-site block for each gate of a both-passive
site suffices for arbitrary-depth PPT. A gate with scalar Grams in one
column already meets the return condition. Blocks of either rank can be used. -/
theorem ctx_shifted_ppt_of_passive_siteA_nonzero_probes
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      (¬ ∃ q : Qubit, ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1) →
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
    have hG := localLiftA_unitary_left g (ctx.hG_unit _ hg).1
    obtain ⟨V,u,hV,hNorm,hBlk,_⟩ := HeadlineShadowGQuantumB2Ge3Closure.both_passive_columns_factorization
      g hG (hPass g hg)
    by_cases hScalar : ∃ q : Qubit, ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1
    · obtain ⟨q, hq⟩ := hScalar
      exact passive_grams_of_one_scalar_column g (mul_eq_one_comm.mp hG) V u
        (fun t => (hV t).1) hBlk q hq
    obtain ⟨h,hh,rB,sB,hProbe⟩ := hProbes g hg hScalar
    let W := localLiftB h * localLiftA g
    let E (i j : M) : CMatrix Qubit Qubit :=
      (partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)).submatrix
        (fun r => (r,rB)) (fun s => (s,sB))
    let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
    let K (q : Qubit) := (V q)ᴴ *
      (∑ p : Qubit, (w (q,p) : ℂ) • ((gBlk h sB p)ᴴ * gBlk h rB p)) * V q
    have hSpan : ∀ i, IsUnit (U i) :=
      ctx_shifted_nonzero_probe_forces_all_spanning ctx H hH hDiag hConn
        d γ hγ hF hSq a b hab hKern w hω g h hg hh V (fun q => (hV q).1) u hNorm hBlk rB sB hProbe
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
    obtain ⟨q, hq⟩ := scalar_column_of_spanning_probe H hH hConn hOdd a b hab
      V (fun q => (hV q).1) u hNorm g hBlk E K hSpan hFactor hRef hProbe
    exact passive_grams_of_one_scalar_column g (mul_eq_one_comm.mp hG) V u
      (fun q => (hV q).1) hBlk q hq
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
theorem ctx_shifted_not_gie_of_passive_siteA_nonzero_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (hProbes : ∀ g, localLiftA g ∈ ctx.G →
      (¬ ∃ q : Qubit, ∀ r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1) →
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
  exact ctx_shifted_ppt_of_passive_siteA_nonzero_probes ctx H hH hDiag hConn d γ hγ hF hSq hOdd a b hab hKern w hw hω hPass hProbes
    word hMem ρM.matrix ρM.positive

open private qubit_insert_ray_word_return
  localLiftA_insertMatterRay_entry from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll
open private insertMatterRay insertMatterRay_mul_apply insertMatterRay_kronecker
  insertMatterRay_sandwich from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster
open private rectangular_sandwich_assoc rectangular_sandwich_nested
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3FinalMaster

private theorem pure_site_probe_gram
    {M : Type*} [Fintype M] (ψ : Qubit → ℂ)
    (g : CMatrix (Qubit × M) (Qubit × M)) (r s : Qubit) :
    siteBProbeOperator (ketBra ψ ψ) g r s =
      (∑ p : Qubit, ψ p • gBlk g s p)ᴴ * (∑ p : Qubit, ψ p • gBlk g r p) := by
  simp only [siteBProbeOperator, ketBra, Matrix.vecMulVec_apply, Pi.star_apply,
    Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]

private theorem pure_site_insert_factor
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (g : CMatrix (Qubit × M) (Qubit × M)) (hg : gᴴ * g = 1)
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (hScalar : ∀ r s, ∃ z : ℂ, siteBProbeOperator (ketBra ψ ψ) g r s = z • 1) :
    ∃ (v : Qubit → ℂ) (D : CMatrix (Qubit × M) (Qubit × M)),
      IsUnit D ∧ localLiftA g * insertMatterRay ψ = insertMatterRay v * D := by
  let A (r : Qubit) : CMatrix M M := ∑ p : Qubit, ψ p • gBlk g r p
  have hGram (r s : Qubit) : ∃ z : ℂ, (A s)ᴴ * A r = z • 1 := by
    simpa only [pure_site_probe_gram] using hScalar r s
  have hSum : ∑ r : Qubit, (A r)ᴴ * A r = 1 := by
    have he (r : Qubit) : (A r)ᴴ * A r =
        ∑ p : Qubit, ∑ q : Qubit, (ψ p * star (ψ q)) • ((gBlk g r q)ᴴ * gBlk g r p) :=
      (pure_site_probe_gram ψ g r r).symm
    simp only [he]
    calc
      _ = ∑ p : Qubit, ∑ q : Qubit, ∑ r : Qubit,
          (ψ p * star (ψ q)) • ((gBlk g r q)ᴴ * gBlk g r p) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := by
        simp only [← Finset.smul_sum, gBlk_col_gram_sum g hg, Fin.sum_univ_two, Fin.zero_ne_one,
          Ne.symm Fin.zero_ne_one, if_true, if_false, smul_zero, add_zero, zero_add, ← add_smul]
        rw [Fin.sum_univ_two, mul_comm (star (ψ 0)), mul_comm (star (ψ 1))] at hψ
        rw [hψ, one_smul]
  obtain ⟨s, x, hx, hxs⟩ : ∃ s : Qubit, ∃ x : ℂ, x ≠ 0 ∧ (A s)ᴴ * A s = x • 1 := by
    obtain ⟨x, hx⟩ := hGram 0 0
    obtain ⟨y, hy⟩ := hGram 1 1
    by_cases h : x = 0
    · have hn : y ≠ 0 := by
        intro hy'
        rw [Fin.sum_univ_two, hx, hy, h, hy', zero_smul, zero_add] at hSum
        exact zero_ne_one hSum
      exact ⟨1,y,hn,hy⟩
    · exact ⟨0,x,h,hx⟩
  have hUnit : IsUnit ((A s)ᴴ * A s) := by
    rw [hxs, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact pow_ne_zero _ hx
  have hLeft := isUnit_of_mul_isUnit_left hUnit
  have hRight := isUnit_of_mul_isUnit_right hUnit
  choose z hz using fun r => hGram r s
  let v (r : Qubit) := z r / x
  have hRow (r : Qubit) : A r = v r • A s := by
    apply hLeft.mul_left_cancel
    rw [hz, Matrix.mul_smul, hxs, smul_smul]
    simp [v, div_mul_cancel₀ _ hx]
  let D : CMatrix (Qubit × M) (Qubit × M) :=
    (1 : CMatrix Qubit Qubit) ⊗ₖ A s
  obtain ⟨S, hS⟩ := hRight
  have hD : IsUnit D := by
    apply IsUnit.of_mul_eq_one ((1 : CMatrix Qubit Qubit) ⊗ₖ (↑S⁻¹ : CMatrix M M))
    have he : A s * (↑S⁻¹ : CMatrix M M) = 1 := by rw [← hS]; exact S.val_inv
    change ((1 : CMatrix Qubit Qubit) ⊗ₖ A s) * ((1 : CMatrix Qubit Qubit) ⊗ₖ _) = 1
    rw [← Matrix.mul_kronecker_mul, he, Matrix.mul_one, Matrix.one_kronecker_one]
  refine ⟨v, D, hD, ?_⟩
  ext ⟨⟨r,t⟩,i⟩ ⟨s',j⟩
  rw [localLiftA_insertMatterRay_entry, insertMatterRay_mul_apply]
  change (if t = s' then A r i j else 0) = _
  rw [hRow]
  by_cases he : t = s'
  · simp [D, Matrix.kroneckerMap_apply, he]
  · simp [D, Matrix.kroneckerMap_apply, he]

/-- A pure factor whose local probe operators are scalar retains a single
matter ray at every depth, even with arbitrary unitary mediator transports.
This covers the scalar commuting-probe case for that pure factor. -/
theorem ctx_pure_product_ppt_of_scalar_pure_site_probes
    (ctx : QuantumContext B)
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hScalar : ∀ g, localLiftA g ∈ ctx.G → ∀ r s, ∃ z : ℂ,
      siteBProbeOperator (ketBra ψ ψ) g r s = z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ ρM) *
        (localCircuit word)ᴴ))).PosSemidef := by
  let M := Qubit × B
  have hGate (g : CMatrix (Qubit × M) (Qubit × M)) (hg : localLiftA g ∈ ctx.G) :=
    pure_site_insert_factor g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) ψ hψ (hScalar g hg)
  obtain ⟨v, R, hR⟩ := qubit_insert_ray_word_return ctx ψ hGate word hMem
  let Y := R * (τ ⊗ₖ ρM) * Rᴴ
  have hOut : localCircuit word * ((ketBra ψ ψ ⊗ₖ τ) ⊗ₖ ρM) * (localCircuit word)ᴴ =
      (insertMatterRay v * Y : Matrix (Whole M) (Qubit × M) ℂ) * (insertMatterRay (M := M) v)ᴴ := by
    rw [insertMatterRay_kronecker, rectangular_sandwich_assoc, hR]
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
  apply isPSDProductSum_ppt
  apply isPSDProductSum_single
  · exact Matrix.posSemidef_vecMulVec_self_star v
  · exact partialTraceRight_positive _ ((hτ.kronecker hρM).mul_mul_conjTranspose_same R)

/-- Native GIE exclusion for a pure factor with scalar local probes. -/
theorem ctx_pure_product_not_gie_of_scalar_pure_site_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (hScalar : ∀ g, localLiftA g ∈ ctx.G → ∀ r s, ∃ z : ℂ,
      siteBProbeOperator (ketBra ψ ψ) g r s = z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut, hω]
  exact ctx_pure_product_ppt_of_scalar_pure_site_probes ctx
    ψ hψ τ hτ hScalar word hMem ρM.matrix ρM.positive


/-- The two prepared rays may be nonorthogonal. The scalar probe condition
is imposed only on the occupied pure site-A factors, and mediator transport
in every letter is unrestricted. -/
theorem ctx_two_pure_slices_ppt_of_scalar_site_probes
    (ctx : QuantumContext B)
    (ψ : Qubit → Qubit → ℂ) (hψ : ∀ j, ∑ r, star (ψ j r) * ψ j r = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ j, (τ j).PosSemidef)
    (hω : ctx.ω.matrix = ∑ j : Qubit, ketBra (ψ j) (ψ j) ⊗ₖ τ j)
    (hScalar : ∀ j g, localLiftA g ∈ ctx.G → ∀ r s, ∃ z : ℂ,
      siteBProbeOperator (ketBra (ψ j) (ψ j)) g r s = z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) *
        (localCircuit word)ᴴ))).PosSemidef := by
  have hP (j : Qubit) := ctx_pure_product_ppt_of_scalar_pure_site_probes ctx
    (ψ j) (hψ j) (τ j) (hτ j) (hScalar j) word hMem ρM hρM
  rw [hω, Fin.sum_univ_two, Matrix.add_kronecker, Matrix.mul_add, Matrix.add_mul,
    HeadlineShadowGQuantumB2R3.partialTraceRight_add]
  exact (hP 0).add (hP 1)

/-- Native GIE exclusion under the same two-ray scalar probe condition. -/
theorem ctx_two_pure_slices_not_gie_of_scalar_site_probes
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (ψ : Qubit → Qubit → ℂ) (hψ : ∀ j, ∑ r, star (ψ j r) * ψ j r = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ j, (τ j).PosSemidef)
    (hω : ctx.ω.matrix = ∑ j : Qubit, ketBra (ψ j) (ψ j) ⊗ₖ τ j)
    (hScalar : ∀ j g, localLiftA g ∈ ctx.G → ∀ r s, ∃ z : ℂ,
      siteBProbeOperator (ketBra (ψ j) (ψ j)) g r s = z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_two_pure_slices_ppt_of_scalar_site_probes ctx ψ hψ τ hτ hω hScalar word hMem
    ρM.matrix ρM.positive

private theorem hermitian_pencil_has_nonzero_singular
    (A D : CMatrix Qubit Qubit) (hA : A.IsHermitian) (hD : D.PosDef)
    (hInd : ∀ t : ℝ, A ≠ (t : ℂ) • D) :
    ∃ t : ℝ, A - (t : ℂ) • D ≠ 0 ∧ ¬ IsUnit (A - (t : ℂ) • D) := by
  let R := CFC.sqrt D
  have hR : R.IsHermitian := by
    have he : 0 ≤ R := CFC.sqrt_nonneg D
    exact (Matrix.nonneg_iff_posSemidef.mp he).isHermitian
  have hD' : R * Rᴴ = D := by
    rw [hR.eq]
    exact CFC.sqrt_mul_sqrt_self D hD.posSemidef.nonneg
  obtain ⟨U,hU⟩ := hD.isStrictlyPositive.sqrt.isUnit
  change (↑U : CMatrix Qubit Qubit) = R at hU
  let S : CMatrix Qubit Qubit := ↑U⁻¹
  have hRS : R * S = 1 := by rw [← hU]; exact U.val_inv
  have hSR : S * R = 1 := by rw [← hU]; exact U.inv_val
  have hRS' : Sᴴ * Rᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hRS, Matrix.conjTranspose_one]
  have hSR' : Rᴴ * Sᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hSR, Matrix.conjTranspose_one]
  let X := S * A * Sᴴ
  have hX : X.IsHermitian := by
    show (S * A * Sᴴ)ᴴ = S * A * Sᴴ
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]
  let t := hX.eigenvalues 0
  refine ⟨t, sub_ne_zero.mpr (hInd t), ?_⟩
  have hXS : ¬ IsUnit (X - (t : ℂ) • (1 : CMatrix Qubit Qubit)) := by
    let V : CMatrix Qubit Qubit := hX.eigenvectorUnitary
    have hSpec : X = V * Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) * Vᴴ := by
      simpa only [V, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hX.spectral_theorem
    have hV : V * Vᴴ = 1 := Unitary.mul_star_self_of_mem hX.eigenvectorUnitary.property
    let d (i : Qubit) := (hX.eigenvalues i : ℂ) - (t : ℂ)
    have hShift : X - (t : ℂ) • (1 : CMatrix Qubit Qubit) = V * Matrix.diagonal d * Vᴴ := by
      have hDiag : Matrix.diagonal d =
          Matrix.diagonal (fun i => (hX.eigenvalues i : ℂ)) - (t : ℂ) • 1 := by
        ext i j
        by_cases he : i = j
        · subst j
          simp [d]
        · simp [d, he]
      rw [hSpec, hDiag, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, hV]
    rw [hShift, Matrix.isUnit_iff_isUnit_det, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Fin.prod_univ_two]
    simp [d, t]
  have hTransport : X - (t : ℂ) • (1 : CMatrix Qubit Qubit) =
      S * (A - (t : ℂ) • D) * Sᴴ := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
    have he : S * D * Sᴴ = 1 := by
      rw [← hD', ← Matrix.mul_assoc, hSR, Matrix.one_mul, hSR']
    rw [he]
  intro he
  apply hXS
  rw [hTransport]
  have hS : IsUnit S := ⟨U⁻¹, rfl⟩
  have hS' : IsUnit Sᴴ := IsUnit.of_mul_eq_one _ hRS'
  exact (hS.mul he).mul hS'

private theorem contractSiteB_sub_smul
    (Q P : CMatrix Qubit Qubit) (R : CMatrix Path Path) (t : ℂ) :
    contractSiteB (Q - t • P) R = contractSiteB Q R - t • contractSiteB P R := by
  simp only [contractSiteB, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
    sub_smul, mul_smul, ← Finset.sum_sub_distrib, Finset.smul_sum]

private theorem contractSiteB_adjoint
    (Q : CMatrix Qubit Qubit) (hQ : Q.IsHermitian) (R : CMatrix Path Path) :
    (contractSiteB Q R)ᴴ = contractSiteB Q Rᴴ := by
  ext i j
  simp only [contractSiteB, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.submatrix_apply, star_sum, star_mul']
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  rw [show star (Q r s) = Q s r from congrFun (congrFun hQ.eq s) r]

private theorem normalized_edge_contraction_hermitian
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (W : CMatrix (Whole (Qubit × B)) (Whole (Qubit × B))) (hW : W ∈ ctx.G)
    (Q : CMatrix Qubit Qubit) (hQ : Q.IsHermitian) :
    ((H a b)⁻¹ • contractSiteB Q (partialTraceRight
      (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ))).IsHermitian := by
  let R (i j : Qubit × B) := partialTraceRight
    (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)
  have hAdj : (R a b)ᴴ = R b a := by
    have hMat : (matUnit b a)ᴴ = matUnit a b := by
      ext i j
      simp [matUnit, Matrix.conjTranspose_apply, and_comm]
    have hWhole :
        (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)ᴴ =
          W * (ctx.ω.matrix ⊗ₖ matUnit a b) * Wᴴ := by
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.conjTranspose_kronecker, ctx.ω.positive.isHermitian.eq, hMat, Matrix.mul_assoc]
    ext r s
    have he (i : Qubit × B) := congrFun (congrFun hWhole (r,i)) (s,i)
    simpa only [R, partialTraceRight, Matrix.conjTranspose_apply, star_sum] using
      Finset.sum_congr rfl fun i _ => he i
  have hab' : a ≠ b := fun he => hab (he ▸ hDiag b)
  have hba : H b a = star (H a b) :=
    (congrFun (congrFun hH.eq b) a).symm
  have hRatio : H a b • contractSiteB Q (R b a) =
      H b a • contractSiteB Q (R a b) := by
    simp only [contractSiteB, Finset.smul_sum, smul_comm (H a b), smul_comm (H b a)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext x y
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW b a a b hab'.symm hab' (x,r) (y,s)
  show ((H a b)⁻¹ • contractSiteB Q (R a b))ᴴ = _
  rw [Matrix.conjTranspose_smul, contractSiteB_adjoint Q hQ, hAdj, star_inv₀, ← hba]
  have hne : H b a ≠ 0 := hba ▸ star_ne_zero.mpr hab
  apply smul_right_injective (CMatrix Qubit Qubit) (mul_ne_zero hab hne)
  change (H a b * H b a) • ((H b a)⁻¹ • contractSiteB Q (R b a)) =
    (H a b * H b a) • ((H a b)⁻¹ • contractSiteB Q (R a b))
  rw [smul_smul, smul_smul, mul_assoc, mul_inv_cancel₀ hne, mul_one,
    mul_right_comm, mul_inv_cancel₀ hab, one_mul, hRatio]

/-- On the weighted signed four-cycle, a definite normalized contraction
and a real-linearly independent Hermitian contraction of the same block
supply the singular probe needed for an arbitrary-word passive return. -/
theorem ctx_weightedSignedC4_ppt_of_passive_siteA_definite_pencils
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
    (hPencils : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ Q P : CMatrix Qubit Qubit,
        Q.IsHermitian ∧ P.IsHermitian ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        ((H a b)⁻¹ • contractSiteB P R).PosDef ∧
        (∀ t : ℝ, contractSiteB Q R ≠ (t : ℂ) • contractSiteB P R))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : CMatrix (Qubit × B) (Qubit × B)) (hρM : ρM.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM) *
        (localCircuit word)ᴴ))).PosSemidef := by
  apply ctx_weightedSignedC4_ppt_of_passive_siteA_singular_probes
    ctx H hH hDiag hConn C a b hab hKern w hw hω hPass ?_ word hMem ρM hρM
  intro g hg
  obtain ⟨h, hh, Q, P, hQ, hP, hDef, hInd⟩ := hPencils g hg
  let W := localLiftB h * localLiftA g
  let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
  let scale := (H a b)⁻¹
  have hScale : scale ≠ 0 := inv_ne_zero hab
  have hA : (scale • contractSiteB Q R).IsHermitian :=
    normalized_edge_contraction_hermitian ctx H hH hDiag a b hab hKern W (ctx.hG_mul _ hh _ hg) Q hQ
  obtain ⟨t, hNe, hSing⟩ := hermitian_pencil_has_nonzero_singular
    (scale • contractSiteB Q R) (scale • contractSiteB P R) hA hDef (by
      intro t he
      apply hInd t
      apply smul_right_injective (CMatrix Qubit Qubit) hScale
      change scale • contractSiteB Q R = scale • ((t : ℂ) • contractSiteB P R)
      rwa [smul_comm scale])
  let L := Q - (t : ℂ) • P
  have hL : L.IsHermitian := by
    show Lᴴ = L
    simp only [L, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_ofReal, hP.eq, hQ.eq]
  have hEq : scale • contractSiteB L R =
      scale • contractSiteB Q R - (t : ℂ) • (scale • contractSiteB P R) := by
    rw [show L = Q - (t : ℂ) • P from rfl, contractSiteB_sub_smul, smul_sub, smul_comm scale]
  refine ⟨h, hh, L, hL, ?_, ?_⟩
  · intro he
    exact hNe (by rw [← hEq, show contractSiteB L R = 0 from he, smul_zero])
  · intro he
    apply hSing
    rw [← hEq, Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
    exact mul_ne_zero (pow_ne_zero _ hScale)
      (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp he))

/-- Native threshold exclusion for the definite probe pencil. -/
theorem ctx_weightedSignedC4_not_gie_of_passive_siteA_definite_pencils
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
    (hPencils : ∀ g, localLiftA g ∈ ctx.G →
      ∃ h, localLiftB h ∈ ctx.G ∧ ∃ Q P : CMatrix Qubit Qubit,
        Q.IsHermitian ∧ P.IsHermitian ∧
        let W := localLiftB h * localLiftA g
        let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
        ((H a b)⁻¹ • contractSiteB P R).PosDef ∧
        (∀ t : ℝ, contractSiteB Q R ≠ (t : ℂ) • contractSiteB P R))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρM : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρM.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_weightedSignedC4_ppt_of_passive_siteA_definite_pencils ctx H hH hDiag hConn C a b hab
    hKern w hw hω hPass hPencils word hMem ρM.matrix ρM.positive


/-- Mediator labels incident to an off-diagonal entry of an admitted gate. -/
def siteMoveSupport
    (S : Set (CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))))
    (i : Qubit × B) : Prop :=
  ∃ g ∈ S, ∃ (r s : Qubit) (j : Qubit × B),
    i ≠ j ∧ (g (r,i) (s,j) ≠ 0 ∨ g (r,j) (s,i) ≠ 0)

/-- If both admitted sites can move mediator labels, their sets of labels
incident to a move intersect. Disjoint sets would produce a common
nontrivial partition preserved by the literal terminal letters. -/
theorem ctx_strictB2_terminal_site_move_supports_intersect
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hConn : IsConnectedGraph H)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (wordT : List (LocalLetter B)) (hMemT : ∀ l ∈ wordT, l.toMatrix ∈ ctx.G)
    (hEqT : localCircuit wordT = ctx.T)
    (hA : ∃ i, siteMoveSupport {g | localLiftA g ∈ ctx.G} i)
    (hB : ∃ j, siteMoveSupport {g | localLiftB g ∈ ctx.G} j) :
    ∃ i, siteMoveSupport {g | localLiftA g ∈ ctx.G} i ∧
      siteMoveSupport {g | localLiftB g ∈ ctx.G} i := by
  classical
  by_contra! hDisjoint
  let A := {g | localLiftA g ∈ ctx.G}
  let B' := {g | localLiftB g ∈ ctx.G}
  let part (i : Qubit × B) := decide (siteMoveSupport A i)
  obtain ⟨i, hi⟩ := hA
  obtain ⟨j, hj⟩ := hB
  have hj' : ¬ siteMoveSupport A j := fun hjA => hDisjoint j hjA hj
  have hPart (l : LocalLetter B) (hl : l ∈ wordT) :
      ∃ σ : Equiv.Perm Bool,
        ∀ p q i j, part i ≠ σ (part j) → l.toMatrix (p,i) (q,j) = 0 := by
    refine ⟨Equiv.refl Bool, ?_⟩
    intro ⟨a,b⟩ ⟨c,d⟩ k m hne
    change part k ≠ part m at hne
    have hkm : k ≠ m := fun he => hne (congrArg part he)
    have he := hMemT l hl
    cases l with
    | siteA g =>
      change localLiftA g ∈ ctx.G at he
      change localLiftA g ((a,b),k) ((c,d),m) = 0
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftA_apply]
      by_cases hbd : b = d
      · rw [if_pos hbd]
        by_contra hn
        have hk : siteMoveSupport A k := ⟨g,he,a,c,m,hkm,Or.inl hn⟩
        have hm : siteMoveSupport A m := ⟨g,he,a,c,k,hkm.symm,Or.inr hn⟩
        exact hne (by simp [part, hk, hm])
      · rw [if_neg hbd]
    | siteB g =>
      change localLiftB g ∈ ctx.G at he
      change localLiftB g ((a,b),k) ((c,d),m) = 0
      rw [HeadlineShadowGQuantumB2GraphDispatch.localLiftB_apply]
      by_cases hac : a = c
      · rw [if_pos hac]
        by_contra hn
        have hk : siteMoveSupport B' k := ⟨g,he,b,d,m,hkm,Or.inl hn⟩
        have hm : siteMoveSupport B' m := ⟨g,he,b,d,k,hkm.symm,Or.inr hn⟩
        have hk' : ¬ siteMoveSupport A k := fun h => hDisjoint k h hk
        have hm' : ¬ siteMoveSupport A m := fun h => hDisjoint m h hm
        exact hne (by simp [part, hk', hm'])
      · rw [if_neg hac]
  have hConst := ctx_strictB2_connected_terminal_partition_constant ctx H hH hDiag hConn hKern
    wordT hEqT part hPart i j
  simp [part, hj'] at hConst
  exact hConst hi

open HeadlineShadowGQuantumB2Ge3ZeroWrapper (twoSite_active_conj_blocks_in_L)
open private inStrictB2L_sub from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper
open private unitary_const_col0_block_grams from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Complete

private theorem diagonal_scalar_of_affine_shifted_conjugate
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : M → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (v : M → ℂ) (x y mass : ℂ) (hy : y ≠ 0) (hmass : mass ≠ 0)
    (U : CMatrix M M) (hU : U = x • 1 + y • (Matrix.diagonal d + γ • H))
    (hGram : U * Uᴴ = mass • 1)
    (hL : InStrictB2L H (Uᴴ * Matrix.diagonal v * U)) :
    ∃ z : ℂ, Matrix.diagonal v = z • 1 := by
  let F := Matrix.diagonal d + γ • H
  have hH' : H = γ⁻¹ • (F - Matrix.diagonal d) := by
    rw [show F - Matrix.diagonal d = γ • H by simp [F], smul_smul, inv_mul_cancel₀ hγ, one_smul]
  obtain ⟨e, c, he⟩ := hL
  let t := c * γ⁻¹
  let e' (i : M) := e i - t * d i
  have hDiag : Matrix.diagonal e - t • Matrix.diagonal d = Matrix.diagonal e' := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [e']
    · simp [hij]
  have hForm : Uᴴ * Matrix.diagonal v * U = Matrix.diagonal e' + t • F := by
    rw [he, hH', smul_smul]
    change Matrix.diagonal e + t • (F - Matrix.diagonal d) = _
    rw [← hDiag, smul_sub]
    abel
  have hUF : U * F = x • F + y • 1 := by
    change U = x • 1 + y • F at hU
    rw [hU, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, one_mul, show F * F = 1 from hSq]
  have hInter : mass • (Matrix.diagonal v * U) =
      U * Matrix.diagonal e' + t • (x • F + y • 1) := by
    calc
      _ = U * (Uᴴ * Matrix.diagonal v * U) := by
        rw [Matrix.mul_assoc Uᴴ, ← Matrix.mul_assoc U Uᴴ, hGram, Matrix.smul_mul, one_mul]
      _ = _ := by rw [hForm, Matrix.mul_add, Matrix.mul_smul, hUF]
  have hEdge (i j : M) (hij : graphAdj H i j) : (mass * y) * v i = y * e' j + t * x := by
    have h := congrFun (congrFun hInter i) j
    have hFij : F i j = γ * H i j := by
      simp [F, hij.1]
    have hUij : U i j = y * F i j := by
      change U = x • 1 + y • F at hU
      rw [hU]
      simp [hij.1]
    simp only [Matrix.smul_apply, Matrix.diagonal_mul, Matrix.add_apply, Matrix.mul_diagonal,
      hUij, hFij, Matrix.one_apply_ne hij.1, smul_eq_mul, mul_zero, add_zero] at h
    apply mul_right_cancel₀ (mul_ne_zero hγ hij.2)
    linear_combination h
  have hConst : ∀ i j, v i = v j := by
    apply distance_two_constant_of_nonbipartite H hH hConn hOdd
    intro i j k hij hik
    exact mul_left_cancel₀ (mul_ne_zero hmass hy)
      ((hEdge j i (graphAdj_symm H hH hij)).trans (hEdge k i (graphAdj_symm H hH hik)).symm)
  let i₀ : M := Classical.arbitrary M
  refine ⟨v i₀, ?_⟩
  ext i j
  by_cases he : i = j
  · subst j
    simpa using hConst i i₀
  · simp [he]

private theorem diagonal_scalar_of_shifted_conjugate_in_shadow
    {M : Type*} [Fintype M] [DecidableEq M] [Nonempty M]
    (H : CMatrix M M) (hH : H.IsHermitian) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : M → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (d : M → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (v : M → ℂ)
    (hL : InStrictB2L H
      ((Matrix.diagonal d + γ • H) * Matrix.diagonal v * (Matrix.diagonal d + γ • H))) :
    ∃ z : ℂ, Matrix.diagonal v = z • 1 := by
  apply diagonal_scalar_of_affine_shifted_conjugate H hH hConn hOdd d γ hγ hSq v
    0 1 1 one_ne_zero one_ne_zero (Matrix.diagonal d + γ • H)
  · simp
  · rw [hF.eq, hSq, one_smul]
  · rwa [hF.eq]

/-- A partner with a diagonal first block and an affine shifted-involution
block with nonzero slope in its first input column forces all passive column Grams to be
scalar. The diagonal readout of the adjoint partner isolates the first
weighted diagonal. This makes the other readout directly invertible. -/
theorem ctx_shifted_passive_grams_of_cross_involution_partner
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hPass : ∀ q, IsPassiveColSlice g q)
    (v₀ : (Qubit × B) → ℂ) (h00 : gBlk h 0 0 = Matrix.diagonal v₀)
    (x y : ℂ) (hy : y ≠ 0)
    (h10 : gBlk h 1 0 = x • 1 + y • (Matrix.diagonal d + γ • H)) :
    ∀ q r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let M := Qubit × B
  let F := Matrix.diagonal d + γ • H
  intro q r s
  let G (a : Qubit) := (gBlk g r a)ᴴ * gBlk g s a
  let v (a : Qubit) (i : M) := G a i i
  have hG (a : Qubit) : G a = Matrix.diagonal (v a) := by
    ext i j
    by_cases he : i = j
    · subst j
      simp [v]
    · rw [Matrix.diagonal_apply_ne _ he]
      exact hPass a r s i j he
  let R (b : Qubit) := (w (0,b) : ℂ) • G 0 + (w (1,b) : ℂ) • G 1
  let f (b : Qubit) (i : M) := (w (0,b) : ℂ) * v 0 i + (w (1,b) : ℂ) * v 1 i
  have hR (b : Qubit) : R b = Matrix.diagonal (f b) := by
    dsimp only [R]
    rw [hG, hG]
    ext i j
    by_cases he : i = j
    · subst j
      simp [f]
    · simp [he]
  have hDiagPart (z : M → ℂ) (b : Qubit) :
      InStrictB2L H ((Matrix.diagonal z)ᴴ * R b * Matrix.diagonal z) := by
    rw [hR, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    exact ⟨fun i => star (z i) * f b i * z i, 0, by simp⟩
  let U : CMatrix M M := x • 1 + y • F
  let mass := ((‖x‖ ^ 2 + ‖y‖ ^ 2 : ℝ) : ℂ)
  have hmass : mass ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hy))))
  have hUAdj : Uᴴ = star x • 1 + star y • F := by
    simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      show Fᴴ = F from hF.eq]
  have hUF : F * F = 1 := hSq
  have hNormComplex (a : ℂ) : star a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  let t := star x * y + star y * x
  have hLeft : Uᴴ * U = mass • 1 + t • F := by
    conv_lhs => rw [hUAdj, show U = x • 1 + y • F from rfl]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, one_mul, mul_one, hUF, mul_comm x (star x), mul_comm y (star y),
      mul_comm x (star y), mul_comm y (star x)]
    rw [hNormComplex, hNormComplex]
    simp only [mass, t, Complex.ofReal_add, add_smul]
    abel
  have hRight : U * Uᴴ = mass • 1 + t • F := by
    conv_lhs => rw [hUAdj, show U = x • 1 + y • F from rfl]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_add,
      smul_smul, one_mul, mul_one, hUF]
    rw [hNormComplex, hNormComplex]
    simp only [mass, t, Complex.ofReal_add, add_smul]
    abel
  have hUnit := localLiftB_unitary_left h (ctx.hG_unit _ hh).1
  have h100 : gBlk h 1 0 = U := h10
  have hFirst := gBlk_col_gram_sum h hUnit 0 0
  simp only [Fin.sum_univ_two, if_true, h00, h100, hLeft] at hFirst
  have ht : t = 0 := by
    obtain ⟨i,j,hij⟩ : ∃ i j, H i j ≠ 0 := by
      by_contra! hz
      exact hNe (Matrix.ext hz)
    have hne : i ≠ j := fun e => hij (e ▸ hDiag j)
    have hFij : F i j = γ * H i j := by simp [F, hne]
    have he := congrFun (congrFun hFirst i) j
    simp only [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.add_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.one_apply_ne hne, Matrix.diagonal_apply_ne _ hne,
      hFij, mul_zero, zero_add] at he
    exact (mul_eq_zero.mp he).resolve_right (mul_ne_zero hγ hij)
  have hLGram : Uᴴ * U = mass • 1 := by rw [hLeft, ht, zero_smul, add_zero]
  have hRGram : U * Uᴴ = mass • 1 := by rw [hRight, ht, zero_smul, add_zero]
  have hAdj : localLiftB hᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftB_conjTranspose]
    exact ctx.hG_adj _ hh
  have hAdj00 : gBlk hᴴ 0 0 = Matrix.diagonal (fun i => star (v₀ i)) := by
    rw [gBlk_conjTranspose, h00, Matrix.diagonal_conjTranspose]
    rfl
  have hAdj01 : gBlk hᴴ 0 1 = Uᴴ := by rw [gBlk_conjTranspose, h100]
  have hProbe₁ : InStrictB2L H ((Uᴴ)ᴴ * Matrix.diagonal (f 1) * Uᴴ) := by
    have hRead := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g hᴴ hg hAdj s r 0 0
    change InStrictB2L H ((gBlk hᴴ 0 0)ᴴ * R 0 * gBlk hᴴ 0 0 +
      (gBlk hᴴ 0 1)ᴴ * R 1 * gBlk hᴴ 0 1) at hRead
    rw [hAdj00, hAdj01] at hRead
    have hp := inStrictB2L_sub hRead (hDiagPart (fun i => star (v₀ i)) 0)
    rwa [add_sub_cancel_left, hR] at hp
  obtain ⟨z₁, hz₁⟩ := diagonal_scalar_of_affine_shifted_conjugate H hH hConn hOdd d γ hγ hSq
    (f 1) (star x) (star y) mass (star_ne_zero.mpr hy) hmass Uᴴ hUAdj
    (by simpa only [Matrix.conjTranspose_conjTranspose] using hLGram) hProbe₁
  have hGram₁₁ : ∃ c : ℂ, (gBlk h 1 1)ᴴ * gBlk h 1 1 = c • 1 := by
    have hSub : (gBlk h 0 0)ᴴ * gBlk h 0 0 =
        ((1 - (‖x‖ ^ 2 + ‖y‖ ^ 2) : ℝ) : ℂ) • (1 : CMatrix M M) := by
      have he := gBlk_col_gram_sum h hUnit 0 0
      simp only [Fin.sum_univ_two, if_true, h100, hLGram] at he
      rw [← eq_sub_iff_add_eq] at he
      rw [he, Complex.ofReal_sub, Complex.ofReal_one, sub_smul, one_smul]
    exact ⟨_, (unitary_const_col0_block_grams h hUnit (mul_eq_one_comm.mp hUnit) _ hSub).2.2.2.2.2.2⟩
  have hProbe₀ : InStrictB2L H (Uᴴ * Matrix.diagonal (f 0) * U) := by
    have hRead := twoSite_active_conj_blocks_in_L ctx H hDiag hNe hKern w hω g h hg hh s r 1 1
    change InStrictB2L H ((gBlk h 1 0)ᴴ * R 0 * gBlk h 1 0 +
      (gBlk h 1 1)ᴴ * R 1 * gBlk h 1 1) at hRead
    obtain ⟨c, hc⟩ := hGram₁₁
    have hPart : InStrictB2L H ((gBlk h 1 1)ᴴ * R 1 * gBlk h 1 1) := by
      rw [hR, hz₁, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hc, smul_smul]
      refine ⟨fun _ => z₁ * c, 0, ?_⟩
      ext i j
      by_cases he : i = j <;> simp [he]
    rw [h100] at hRead
    have hp := inStrictB2L_sub hRead hPart
    rwa [add_sub_cancel_right, hR] at hp
  have hz₀ := diagonal_scalar_of_affine_shifted_conjugate H hH hConn hOdd d γ hγ hSq
    (f 0) x y mass hy hmass U rfl hRGram hProbe₀
  have hForm (b : Qubit) : ∃ z : ℂ, Matrix.diagonal (f b) = z • 1 := by
    fin_cases b
    · exact hz₀
    · exact ⟨z₁,hz₁⟩
  choose z hz using hForm
  have hEq (b : Qubit) (i j : M) : f b i = f b j := by
    have hi := congrFun (congrFun (hz b) i) i
    have hj := congrFun (congrFun (hz b) j) j
    simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] at hi hj
    exact hi.trans hj.symm
  have hDet' : (w (0, 0) : ℂ) * w (1, 1) - (w (0, 1) : ℂ) * w (1, 0) ≠ 0 := by
    exact_mod_cast hDet
  have hConst (i j : M) : v q i = v q j := by
    have he₀ := hEq 0 i j
    have he₁ := hEq 1 i j
    dsimp only [f] at he₀ he₁
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show
      ((w (0, 0) : ℂ) * w (1, 1) - (w (0, 1) : ℂ) * w (1, 0)) *
        (v q i - v q j) = 0 from ?_)).resolve_left hDet'
    have hCases : q = 0 ∨ q = 1 := by fin_cases q <;> simp
    rcases hCases with rfl | rfl
    · linear_combination (w (1, 1) : ℂ) * he₀ - (w (1, 0) : ℂ) * he₁
    · linear_combination (w (0, 0) : ℂ) * he₁ - (w (0, 1) : ℂ) * he₀
  let i₀ : M := Classical.arbitrary M
  refine ⟨v q i₀, ?_⟩
  change G q = _
  rw [hG]
  ext i j
  by_cases he : i = j
  · subst j
    simpa using hConst i i₀
  · simp [he]

/-- The cross-involution partner closes the passive branch for arbitrary
word depth, including gates whose forward-order probes all vanish. -/
theorem ctx_shifted_ppt_of_passive_siteA_cross_involution_partner
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (v₀ : (Qubit × B) → ℂ) (h00 : gBlk h 0 0 = Matrix.diagonal v₀)
    (x y : ℂ) (hy : y ≠ 0)
    (h10 : gBlk h 1 0 = x • 1 + y • (Matrix.diagonal d + γ • H))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit word)ᴴ))).PosSemidef := by
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρ hρ
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :=
    ctx_shifted_passive_grams_of_cross_involution_partner ctx H hH hDiag hNe hConn hOdd d γ hγ hF
      hSq hKern w hω hDet g h hg hh (hPass g hg) v₀ h00 x y hy h10
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨x,hx⟩ := hGram g hg 0 0 0
  obtain ⟨β,hβ⟩ := hGram g hg 0 0 1
  obtain ⟨z,hz⟩ := hGram gᴴ hAdj 0 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact ⟨x,β,z,hx,hβ,hz⟩

set_option maxHeartbeats 800000 in
private theorem spectral_probe_locks_bipartite_rays
    {M : Type*} [Fintype M] [DecidableEq M]
    (side : M → Bool) (hOther : ∀ i, ∃ j, side j ≠ side i)
    (E : CMatrix Qubit Qubit) (hE : E.IsHermitian) (hInv : IsUnit E)
    (hDistinct : ∀ z : ℂ, E * E ≠ z • 1)
    (V : Qubit → CMatrix M M) (hV : ∀ q, (V q)ᴴ * V q = 1)
    (u : Qubit → M → Qubit → ℂ)
    (hNorm : ∀ q i, ∑ r, ‖u q i r‖ ^ 2 = 1)
    (hCross : ∀ i j, ((V 0)ᴴ * V 1) i j * (∑ r, star (u 0 i r) * u 1 j r) = 0)
    (coef : M → M → Qubit → ℂ)
    (hFactor : ∀ i j, side i ≠ side j →
      E = Matrix.of (fun r q => u q j r) * Matrix.diagonal (coef i j) *
        (Matrix.of (fun r q => u q i r))ᴴ) :
    ∀ q i j r s, star (u q i r) * u q i s = star (u q j r) * u q j s := by
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  let D (i j : M) := Matrix.diagonal (coef i j)
  change ∀ i j, side i ≠ side j → E = U j * D i j * (U i)ᴴ at hFactor
  have hUnit (i : M) : IsUnit (U i) := by
    obtain ⟨j,hj⟩ := hOther i
    have he : IsUnit (U i * D j i * (U j)ᴴ) := hFactor j i hj ▸ hInv
    exact isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left he)
  have hCoef (i j : M) (hij : side i ≠ side j) (q : Qubit) : coef i j q ≠ 0 := by
    have he : IsUnit (U j * D i j * (U i)ᴴ) := hFactor i j hij ▸ hInv
    have hd : IsUnit (D i j) := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left he)
    exact isUnit_iff_ne_zero.mp ((Pi.isUnit_iff.mp (Matrix.isUnit_diagonal.mp hd)) q)
  have hSame (i j : M) (hij : side i = side j) (q : Qubit) :
      ∃ z : ℂ, z ≠ 0 ∧ u q j = z • u q i := by
    obtain ⟨k,hk⟩ := hOther i
    have hkj : side k ≠ side j := hij ▸ hk
    have he := (matrix_adj_isUnit_of_isUnit (hUnit k)).mul_right_cancel
      ((hFactor k i hk).symm.trans (hFactor k j hkj))
    refine ⟨coef k i q / coef k j q, div_ne_zero (hCoef k i hk q) (hCoef k j hkj q), ?_⟩
    funext r
    have hv := congrFun (congrFun he r) q
    simp only [D, U, Matrix.mul_diagonal, Matrix.of_apply] at hv
    change u q j r = (coef k i q / coef k j q) * u q i r
    apply mul_right_cancel₀ (hCoef k j hkj q)
    rw [← hv, mul_right_comm, div_mul_cancel₀ _ (hCoef k j hkj q), mul_comm]
  let ip (i j : M) := ∑ r, star (u 0 i r) * u 1 j r
  let A := (V 0)ᴴ * V 1
  have hAL : Aᴴ * A = 1 := by
    simp only [A, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (V 0) (V 0)ᴴ, mul_eq_one_comm.mp (hV 0), Matrix.one_mul, hV 1]
  have hAR : A * Aᴴ = 1 := mul_eq_one_comm.mp hAL
  have hIPCol (i j : M) (z : ℂ) (hz : u 1 j = z • u 1 i) : ip i j = z * ip i i := by
    simp only [ip, hz, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hIPRow (i j : M) (z : ℂ) (hz : u 0 j = z • u 0 i) : ip j i = star z * ip i i := by
    simp only [ip, hz, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ => by ring
  have hInner (i j : M) : (U i)ᴴ * U j  = Matrix.of (fun q t =>
      ∑ r, star (u q i r) * u t j r) := by
    ext q t
    rfl
  have hDiagSelf (i : M) (q : Qubit) : ((U i)ᴴ * U i) q q = 1 := by
    rw [hInner]
    simp only [Matrix.of_apply, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_sum, hNorm, Complex.ofReal_one]
  have hFlipZero (i j : M) (he : ip j i = 0) : ((U i)ᴴ * U j) 1 0 = 0 := by
    have hv := congrArg star he
    simpa only [ip, star_sum, star_zero, star_mul', star_star, hInner, Matrix.of_apply,
      mul_comm] using hv
  have hSelf (i : M) : ip i i = 0 := by
    by_contra hn
    obtain ⟨j, hj⟩ : ∃ j, A i j ≠ 0 := by
      by_contra! he
      have hh := congrFun (congrFun hAR i) i
      simp [Matrix.mul_apply, he] at hh
    obtain ⟨k, hk⟩ : ∃ k, A k i ≠ 0 := by
      by_contra! he
      have hh := congrFun (congrFun hAL i) i
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, he] at hh
    have hij : side i ≠ side j := by
      intro hEq
      obtain ⟨z,hz,he⟩ := hSame i j hEq 1
      have hv : ip i j = 0 := (mul_eq_zero.mp (hCross i j)).resolve_left hj
      rw [hIPCol i j z he] at hv
      exact (mul_ne_zero hz hn) hv
    have hki : side k ≠ side i := by
      intro hEq
      obtain ⟨z,hz,he⟩ := hSame i k hEq.symm 0
      have hv : ip k i = 0 := (mul_eq_zero.mp (hCross k i)).resolve_left hk
      rw [hIPRow i k z he] at hv
      exact (mul_ne_zero (star_ne_zero.mpr hz) hn) hv
    have hBool (x y z : Bool) (hy : x ≠ y) (hz : z ≠ x) : z = y := by
      cases x <;> cases y <;> cases z <;> first | rfl | exact (hy rfl).elim | exact (hz rfl).elim
    have hjk := hBool (side i) (side j) (side k) hij hki
    have hji0 : ip j i = 0 := by
      obtain ⟨z,hz,he⟩ := hSame j k hjk.symm 0
      have hki0 : ip k i = 0 := (mul_eq_zero.mp (hCross k i)).resolve_left hk
      have hRel : ip k i = star z * ip j i := by
        simp only [ip, he, Pi.smul_apply, smul_eq_mul, star_mul', Finset.mul_sum]
        exact Finset.sum_congr rfl fun r _ => by ring
      rw [hRel] at hki0
      exact (mul_eq_zero.mp hki0).resolve_left (star_ne_zero.mpr hz)
    have hij0 : ip i j = 0 := (mul_eq_zero.mp (hCross i j)).resolve_left hj
    have hDiagCross : (U j)ᴴ * U i = Matrix.diagonal (fun q => ((U j)ᴴ * U i) q q) := by
      ext q t
      fin_cases q <;> fin_cases t
      · exact (Matrix.diagonal_apply_eq _ _).symm
      · exact hji0.trans (Matrix.diagonal_apply_ne _ (by decide)).symm
      · exact (hFlipZero j i hij0).trans (Matrix.diagonal_apply_ne _ (by decide)).symm
      · exact (Matrix.diagonal_apply_eq _ _).symm
    let d (q : Qubit) := coef j i q * ((U j)ᴴ * U i) q q
    have hMove : E * U i = U i * Matrix.diagonal d := by
      conv_lhs => rw [hFactor j i hij.symm]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hDiagCross]
      rw [Matrix.diagonal_mul_diagonal]
    let G := (U i)ᴴ * U i
    have hHerm : G * Matrix.diagonal d = (Matrix.diagonal d)ᴴ * G := by
      have he := congrArg (fun X => (U i)ᴴ * X) hMove
      change (U i)ᴴ * (E * U i) = (U i)ᴴ * (U i * Matrix.diagonal d) at he
      rw [← Matrix.mul_assoc (U i)ᴴ (U i)] at he
      have hAdj := congrArg Matrix.conjTranspose he
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hE.eq,
        Matrix.mul_assoc] at hAdj
      exact he.symm.trans hAdj
    have hReal (q : Qubit) : d q = star (d q) := by
      have he := congrFun (congrFun hHerm q) q
      simpa only [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        G, hDiagSelf, one_mul, mul_one, Pi.star_apply] using he
    have hEq : d 1 = d 0 := by
      have he := congrFun (congrFun hHerm 0) 1
      simp only [Matrix.mul_diagonal, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul,
        Pi.star_apply, ← hReal 0, G, hInner, Matrix.of_apply] at he
      exact mul_left_cancel₀ hn (he.trans (mul_comm _ _))
    have hConst : Matrix.diagonal d = d 0 • (1 : CMatrix Qubit Qubit) := by
      ext q t
      fin_cases q <;> fin_cases t <;> simp [hEq]
    have hScalar : E = d 0 • (1 : CMatrix Qubit Qubit) := by
      apply (hUnit i).mul_right_cancel
      simpa only [hConst, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul] using hMove
    exact hDistinct (d 0 * d 0) (by rw [hScalar, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.one_mul])
  have hU (i : M) : (U i)ᴴ * U i = 1 := by
    ext q t
    fin_cases q <;> fin_cases t
    · exact (hDiagSelf i 0).trans (Matrix.one_apply_eq _).symm
    · exact (hSelf i).trans (Matrix.one_apply_ne (by decide)).symm
    · exact (hFlipZero i i (hSelf i)).trans (Matrix.one_apply_ne (by decide)).symm
    · exact (hDiagSelf i 1).trans (Matrix.one_apply_eq _).symm
  have hUR (i : M) : U i * (U i)ᴴ = 1 := mul_eq_one_comm.mp (hU i)
  have hStep (i j : M) (hij : side i ≠ side j) (q r s : Qubit) :
     star (u q i r) * u q i s = star (u q j r) * u q j s := by
    let X := (U i)ᴴ * E * U i
    let v : Qubit → ℂ := fun q => star (coef i j q) * coef i j q
    have hSquare : E * E = U i * Matrix.diagonal v * (U i)ᴴ := by
      calc
        _ = Eᴴ * E := by rw [hE.eq]
        _ = (U j * D i j * (U i)ᴴ)ᴴ * (U j * D i j * (U i)ᴴ) := by rw [← hFactor i j hij]
        _ = _ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (U j)ᴴ, hU j, Matrix.one_mul, ← Matrix.mul_assoc (D i j)ᴴ,
            show (D i j)ᴴ * D i j = Matrix.diagonal v by
              rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]; rfl]
    have hDif : v 0 ≠ v 1 := by
      intro he
      apply hDistinct (v 0)
      have hd : Matrix.diagonal v = v 0 • (1 : CMatrix Qubit Qubit) := by
        ext q t
        fin_cases q <;> fin_cases t <;> simp [← he]
      rw [hSquare, hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUR]
    have hX2 : X * X = Matrix.diagonal v := by
      calc
        _ = (U i)ᴴ * (E * E) * U i := by
          simp only [X, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (U i), hUR, Matrix.one_mul]
        _ = _ := by
          rw [hSquare, ← Matrix.mul_assoc (U i)ᴴ, ← Matrix.mul_assoc (U i)ᴴ,
            hU, Matrix.one_mul, Matrix.mul_assoc, hU, Matrix.mul_one]
    have hDX : X = Matrix.diagonal (fun q => X q q) := by
      ext q t
      by_cases he : q = t
      · subst t
        exact (Matrix.diagonal_apply_eq _ _).symm
      have hne : v q ≠ v t := by
        fin_cases q <;> fin_cases t <;> first | exact (he rfl).elim | exact hDif | exact hDif.symm
      have hh : X * Matrix.diagonal v = Matrix.diagonal v * X := by
        rw [← hX2]
        exact (Matrix.mul_assoc X X X).symm
      have hj := congrFun (congrFun hh q) t
      simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hj
      have hMul : X q t * (v t - v q) = 0 := by linear_combination hj
      exact ((mul_eq_zero.mp hMul).resolve_right (sub_ne_zero.mpr hne.symm)).trans
        (Matrix.diagonal_apply_ne _ he).symm
    have hMove : U i * Matrix.diagonal (fun q => X q q) = U j * D i j := by
      calc
        _ = E * U i := by
          rw [← hDX]
          simp only [X, Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (U i), hUR, Matrix.one_mul]
        _ = _ := by
          conv_lhs => rw [hFactor i j hij]
          rw [Matrix.mul_assoc, hU, Matrix.mul_one]
    have hp (v : Qubit) : coef i j q * u q j v = X q q * u q i v := by
      have he := congrFun (congrFun hMove v) q
      simpa only [U, D, Matrix.mul_diagonal, Matrix.of_apply, mul_comm] using he.symm
    exact (unit_scaled_vec_projectors _ _ _ _ (hCoef i j hij q)
      (hNorm q j) (hNorm q i) hp r s).symm
  intro q i j r s
  by_cases hSide : side i = side j
  · obtain ⟨z, hz, hu⟩ := hSame i j hSide q
    apply unit_scaled_vec_projectors (u q i) (u q j) z 1 hz (hNorm q i) (hNorm q j) _ r s
    intro r₀
    simpa only [Pi.smul_apply, smul_eq_mul, one_mul] using (congrFun hu r₀).symm
  · exact hStep i j hSide q r s

open private weighted_c4_opposite_side_adj exists_opposite_side_except
  from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3CompleteAll

/-- An invertible Hermitian edge contraction with distinct squared
eigenvalues forces scalar passive Grams on the weighted signed four-cycle.
A single such contraction suffices, including an indefinite contraction. -/
theorem ctx_weightedSignedC4_passive_grams_of_nondegenerate_contraction
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
    (C : WeightedSignedC4Gauge (Qubit × B) H)
    (a b : Qubit × B) (hab : H a b ≠ 0)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (g h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
    (hg : localLiftA g ∈ ctx.G) (hh : localLiftB h ∈ ctx.G)
    (hPass : ∀ q, IsPassiveColSlice g q)
    (Q : CMatrix Qubit Qubit) (hQ : Q.IsHermitian)
    (hProbe :
      let W := localLiftB h * localLiftA g
      let R := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit b a) * Wᴴ)
      let E := (H a b)⁻¹ • contractSiteB Q R
      IsUnit E ∧ ∀ z : ℂ, E * E ≠ z • 1) :
    ∀ q r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
  let M := Qubit × B
  let W := localLiftB h * localLiftA g
  let R (i j : M) := partialTraceRight (W * (ctx.ω.matrix ⊗ₖ matUnit j i) * Wᴴ)
  let T (i j : M) := contractSiteB Q (R i j)
  let E := (H a b)⁻¹ • T a b
  have hW := ctx.hG_mul _ hh _ hg
  have hE : E.IsHermitian :=
    normalized_edge_contraction_hermitian ctx H hH hDiag a b hab hKern W hW Q hQ
  obtain ⟨V,u,hV,hNorm,hBlk,hCross⟩ := HeadlineShadowGQuantumB2Ge3Closure.both_passive_columns_factorization
    g (localLiftA_unitary_left g (ctx.hG_unit _ hg).1) hPass
  let U (i : M) : CMatrix Qubit Qubit := Matrix.of (fun r q => u q i r)
  let P (q r s : Qubit) := (V q)ᴴ *
    (∑ t : Qubit, (w (q,t) : ℂ) • ((gBlk h s t)ᴴ * gBlk h r t)) * V q
  let K (q : Qubit) := ∑ r : Qubit, ∑ s : Qubit, Q s r • P q r s
  have hFact (i j : M) : T i j = U j * Matrix.diagonal (fun q => K q i j) * (U i)ᴴ := by
    have hb (r s : Qubit) :
        (R i j).submatrix (fun t => (t,r)) (fun t => (t,s)) =
          U j * Matrix.diagonal (fun q => P q r s i j) * (U i)ᴴ := by
      simp only [R, hω]
      exact passive_edge_probe_factorization w g h V u hBlk r s i j
    have hd : Matrix.diagonal (fun q => K q i j) =
        ∑ r : Qubit, ∑ s : Qubit, Q s r • Matrix.diagonal (fun q => P q r s i j) := by
      ext k l
      by_cases he : k = l
      · subst l
        simp [K, Matrix.sum_apply, Matrix.smul_apply]
      · simp [he, Matrix.sum_apply, Matrix.smul_apply]
    rw [hd]
    simp only [T, contractSiteB, hb, Matrix.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hRat (i j : M) (hij : H i j ≠ 0) : H a b • T i j = H i j • T a b := by
    simp only [T, contractSiteB, Finset.smul_sum, smul_comm (H a b), smul_comm (H i j)]
    refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
    congr 1
    ext x y
    exact ctx_matter_matUnit_edge_ratio ctx H hDiag hKern W hW i j a b
      (fun e => hij (e ▸ hDiag j)) (fun e => hab (e ▸ hDiag b)) (x,r) (y,s)
  let side (i : M) := decide ((C.e.symm i).val < 2)
  have hOther (i : M) : ∃ j, side j ≠ side i := by
    obtain ⟨k, _, hk⟩ := exists_opposite_side_except (C.e.symm i) 0
    refine ⟨C.e k, fun he => hk ?_⟩
    have hSide : side (C.e k) = decide (k.val < 2) := by simp [side]
    rw [hSide] at he
    have hf (p q : Prop) [Decidable p] [Decidable q] (he : decide p = decide q) : p = q := by
      by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq] at he ⊢
    exact hf _ _ he.symm
  have hn (i j : M) (hij : side i ≠ side j) : H i j ≠ 0 := by
    have he : ((C.e.symm i).val < 2) ≠ ((C.e.symm j).val < 2) := by
      intro he
      apply hij
      change decide ((C.e.symm i).val < 2) = decide ((C.e.symm j).val < 2)
      by_cases hi : (C.e.symm i).val < 2 <;> by_cases hj : (C.e.symm j).val < 2 <;> simp [hi, hj] at he ⊢
    simpa only [C.e.apply_symm_apply] using weighted_c4_opposite_side_adj H C _ _ he
  let coef (i j : M) (q : Qubit) := (H i j)⁻¹ * K q i j
  have hFactor (i j : M) (hij : side i ≠ side j) :
      E = U j * Matrix.diagonal (coef i j) * (U i)ᴴ := by
    have hn' := hn i j hij
    have hNormEq : T i j = H i j • E := by
      apply smul_right_injective (CMatrix Qubit Qubit) hab
      change H a b • T i j = H a b • (H i j • ((H a b)⁻¹ • T a b))
      rw [smul_comm (H a b) (H i j), smul_smul (H a b) ((H a b)⁻¹), mul_inv_cancel₀ hab, one_smul]
      exact hRat i j hn'
    have he : E = (H i j)⁻¹ • T i j := by
      rw [hNormEq, smul_smul, inv_mul_cancel₀ hn', one_smul]
    rw [he, hFact, ← Matrix.smul_mul, ← Matrix.mul_smul]
    congr 2
    ext q t
    by_cases ht : q = t <;> simp [coef, ht]
  have hConst := spectral_probe_locks_bipartite_rays side hOther E hE hProbe.1 hProbe.2
    V (fun q => (hV q).1) u hNorm hCross coef hFactor
  intro q r s
  refine ⟨star (u q a r) * u q a s, ?_⟩
  rw [hBlk, hBlk, Matrix.conjTranspose_mul, Matrix.diagonal_conjTranspose]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (V q)ᴴ (V q), (hV q).1,
    Matrix.one_mul, Matrix.diagonal_mul_diagonal]
  ext i j
  by_cases he : i = j
  · subst j
    simpa only [Matrix.diagonal_apply_eq, Pi.mul_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, Matrix.one_apply_eq, mul_one] using hConst q i a r s
  · simp [he]

/-- A single invertible contraction with distinct squared eigenvalues for
each passive gate supplies an arbitrary-depth weighted signed four-cycle
PPT return. -/
theorem ctx_weightedSignedC4_ppt_of_passive_siteA_nondegenerate_contractions
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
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
        let E := (H a b)⁻¹ • contractSiteB Q R
        IsUnit E ∧ ∀ z : ℂ, E * E ≠ z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit word)ᴴ))).PosSemidef := by
  have hGram (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G) :
      ∀ q r s, ∃ z : ℂ, (gBlk g r q)ᴴ * gBlk g s q = z • 1 := by
    obtain ⟨h, hh, Q, hQ, hE⟩ := hProbes g hg
    exact ctx_weightedSignedC4_passive_grams_of_nondegenerate_contraction ctx H hH hDiag C a b hab
      hKern w hω g h hg hh (hPass g hg) Q hQ hE
  apply HeadlineShadowGQuantumB2Ge3Closure.ctx_diagonal_ppt_of_scalar_gram_siteA
    ctx w hw hω ?_ word hMem ρ hρ
  intro g hg
  have hAdj : localLiftA gᴴ ∈ ctx.G := by
    rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_conjTranspose]
    exact ctx.hG_adj _ hg
  obtain ⟨x,hx⟩ := hGram g hg 0 0 0
  obtain ⟨y,hy⟩ := hGram g hg 0 0 1
  obtain ⟨z,hz⟩ := hGram gᴴ hAdj 0 0 1
  rw [gBlk_conjTranspose, gBlk_conjTranspose, Matrix.conjTranspose_conjTranspose] at hz
  exact ⟨x,y,z,hx,hy,hz⟩

theorem ctx_weightedSignedC4_not_gie_of_passive_siteA_nondegenerate_contractions
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0)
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
        let E := (H a b)⁻¹ • contractSiteB Q R
        IsUnit E ∧ ∀ z : ℂ, E * E ≠ z • 1)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_weightedSignedC4_ppt_of_passive_siteA_nondegenerate_contractions ctx H hH hDiag C
    a b hab hKern w hw hω hPass hProbes word hMem
    ρ.matrix ρ.positive

theorem ctx_shifted_not_gie_of_passive_siteA_cross_involution_partner
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (w : Path → ℝ) (hw : ∀ p, 0 ≤ w p)
    (hω : ctx.ω.matrix = Matrix.diagonal (fun p => (w p : ℂ)))
    (hDet : w (0, 0) * w (1, 1) - w (0, 1) * w (1, 0) ≠ 0)
    (hPass : ∀ g, localLiftA g ∈ ctx.G → ∀ q, IsPassiveColSlice g q)
    (h : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hh : localLiftB h ∈ ctx.G)
    (v₀ : (Qubit × B) → ℂ) (h00 : gBlk h 0 0 = Matrix.diagonal v₀)
    (x y : ℂ) (hy : y ≠ 0)
    (h10 : gBlk h 1 0 = x • 1 + y • (Matrix.diagonal d + γ • H))
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_shifted_ppt_of_passive_siteA_cross_involution_partner ctx H hH hDiag hNe hConn
    hOdd d γ hγ hF hSq hKern w hw hω hDet hPass h hh v₀ h00 x y hy h10 word hMem
    ρ.matrix ρ.positive

open private gBlk_mul_zw from SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3ZeroWrapper

private theorem pure_probe_after_mediator_transport
    {M : Type*} [Fintype M] [DecidableEq M]
    (ψ : Qubit → ℂ) (g : CMatrix (Qubit × M) (Qubit × M)) (V : CMatrix M M) (r s : Qubit) :
    siteBProbeOperator (ketBra ψ ψ) (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ V)) r s =
      Vᴴ * siteBProbeOperator (ketBra ψ ψ) g r s * V := by
  let L := (1 : CMatrix Qubit Qubit) ⊗ₖ V
  have hL (a b : Qubit) : gBlk L a b = if a = b then V else 0 := by
    ext i j
    by_cases he : a = b <;> simp [L, gBlk, Matrix.kroneckerMap_apply, he]
  have hBlk (a b : Qubit) : gBlk (g * L) a b = gBlk g a b * V := by
    rw [gBlk_mul_zw, hL, hL]
    have hb : b = 0 ∨ b = 1 := by fin_cases b <;> simp
    rcases hb with rfl | rfl <;> simp
  simp only [show (1 : CMatrix Qubit Qubit) ⊗ₖ V = L from rfl, pure_site_probe_gram,
    hBlk, ← Matrix.smul_mul, ← Finset.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc]

private theorem admitted_mediator_transport_mul
    (ctx : QuantumContext B)
    (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B))) (hg : localLiftA g ∈ ctx.G)
    (V : CMatrix (Qubit × B) (Qubit × B))
    (hV : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ V) ∈ ctx.G) :
    localLiftA (g * ((1 : CMatrix Qubit Qubit) ⊗ₖ V)) ∈ ctx.G := by
  rw [← HeadlineShadowGQuantumB2GraphDispatch.localLiftA_mul]
  exact ctx.hG_mul _ hg _ hV

private theorem diagonal_of_phase_conjugate_in_shadow
    {M : Type*} [Fintype M] [DecidableEq M]
    (H A : CMatrix M M) (u : M → ℂ)
    (i j k l : M) (hij : i ≠ j) (hkl : k ≠ l)
    (hH₀ : H i j ≠ 0) (hH₁ : H k l ≠ 0)
    (hPhase : star (u i) * u j ≠ star (u k) * u l)
    (hA : InStrictB2L H A)
    (hU : InStrictB2L H ((Matrix.diagonal u)ᴴ * A * Matrix.diagonal u)) :
    ∃ v : M → ℂ, A = Matrix.diagonal v := by
  obtain ⟨v,c,hv⟩ := hA
  obtain ⟨d,e,hE⟩ := hU
  have hCoeff (p q : M) (hpq : p ≠ q) (hHpq : H p q ≠ 0) : c * (star (u p) * u q) = e := by
    have h := congrFun (congrFun hE p) q
    simp only [hv, Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul,
      Pi.star_apply, Matrix.add_apply, Matrix.diagonal_apply_ne _ hpq,
      zero_add, Matrix.smul_apply, smul_eq_mul] at h
    apply mul_right_cancel₀ hHpq
    linear_combination h
  have hc : c = 0 := by
    by_contra hn
    exact hPhase (mul_left_cancel₀ hn ((hCoeff i j hij hH₀).trans (hCoeff k l hkl hH₁).symm))
  exact ⟨v, by simpa [hc] using hv⟩

/-- Two admitted mediator-only transports settle the two-ray passive
return from the literal Type-II preparation. The diagonal transport
separates two shadow edges, and the shifted involution forces the
surviving diagonal slice Grams to be scalar. -/
theorem ctx_two_pure_slices_ppt_of_shared_transports
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → Qubit → ℂ) (hψ : ∀ j, ∑ r, star (ψ j r) * ψ j r = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ j, (τ j).PosSemidef)
    (hIndep : ∀ x y : ℂ, x • τ 0 + y • τ 1 = 0 → x = 0 ∧ y = 0)
    (hω : ctx.ω.matrix = ∑ j : Qubit, ketBra (ψ j) (ψ j) ⊗ₖ τ j)
    (phase : (Qubit × B) → ℂ)
    (hPhaseMem : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal phase) ∈ ctx.G)
    (i j k l : Qubit × B) (hij : H i j ≠ 0) (hkl : H k l ≠ 0)
    (hPhase : star (phase i) * phase j ≠ star (phase k) * phase l)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hFMem : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ (Matrix.diagonal d + γ • H)) ∈ ctx.G)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit word)ᴴ))).PosSemidef := by
  apply ctx_two_pure_slices_ppt_of_scalar_site_probes ctx ψ hψ τ hτ hω ?_ word hMem ρ hρ
  have hω' (a b c d : Qubit) : ctx.ω.matrix (a,b) (c,d) =
      ∑ t : Qubit, ψ t a * star (ψ t c) * τ t b d := by
    simp only [hω, Matrix.sum_apply, Matrix.kroneckerMap_apply, ketBra, Matrix.vecMulVec_apply,
      Pi.star_apply]
  have hL (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G) (t r s : Qubit) :
      InStrictB2L H (siteBProbeOperator (ketBra (ψ t) (ψ t)) g r s) := by
    rw [pure_site_probe_gram]
    exact ((HeadlineShadowGQuantumB2Ge3Closure.ctx_rank_two_pure_slice_probes_in_strictB2L
      ctx H hH hDiag hNe hKern ψ τ hIndep hω' g hg).1 t s r).1
  intro t g hg r s
  let A := siteBProbeOperator (ketBra (ψ t) (ψ t)) g r s
  let F := Matrix.diagonal d + γ • H
  have hConjPhase : InStrictB2L H ((Matrix.diagonal phase)ᴴ * A * Matrix.diagonal phase) := by
    rw [← pure_probe_after_mediator_transport]
    exact hL _ (admitted_mediator_transport_mul ctx g hg _ hPhaseMem) t r s
  obtain ⟨v,hv⟩ := diagonal_of_phase_conjugate_in_shadow H A phase i j k l
    (fun he => hij (he ▸ hDiag j)) (fun he => hkl (he ▸ hDiag l)) hij hkl hPhase
    (hL g hg t r s) hConjPhase
  have hConjF : InStrictB2L H (F * Matrix.diagonal v * F) := by
    have h := hL _ (admitted_mediator_transport_mul ctx g hg _ hFMem) t r s
    rw [pure_probe_after_mediator_transport] at h
    change InStrictB2L H (Fᴴ * A * F) at h
    simpa only [show Fᴴ = F from hF.eq, hv] using h
  change ∃ z : ℂ, A = z • 1
  rw [hv]
  exact diagonal_scalar_of_shifted_conjugate_in_shadow H hH hConn hOdd d γ hγ hF hSq v hConjF


/-- Pure-product PPT holds if each shadow edge joins two rows that
overlap in a column of some admitted mediator-only gate at site A.
The gate may depend on the edge. This criterion uses no site-B probes. -/
theorem ctx_pure_product_ppt_of_overlapping_mediator_transports
    (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef) (hTr : τ.trace = 1)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (hOverlap : ∀ i j, graphAdj H i j →
      ∃ (V : CMatrix (Qubit × B) (Qubit × B)) (k : Qubit × B),
        localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ V) ∈ ctx.G ∧ V i k ≠ 0 ∧ V j k ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : CMatrix (Qubit × B) (Qubit × B)) (hρ : ρ.PosSemidef) :
    (Classification.partialTranspose
      (partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ) *
        (localCircuit word)ᴴ))).PosSemidef := by
  rw [hω]
  apply ctx_pure_product_ppt_of_scalar_pure_site_probes ctx ψ hψ τ hτ ?_ word hMem ρ hρ
  have hω' (a b c d : Qubit) : ctx.ω.matrix (a,b) (c,d) =
      ψ a * star (ψ c) * τ b d := by
    simp only [hω, Matrix.kroneckerMap_apply, ketBra, Matrix.vecMulVec_apply, Pi.star_apply]
  have hDiagProbe (g : CMatrix (Qubit × (Qubit × B)) (Qubit × (Qubit × B)))
      (hg : localLiftA g ∈ ctx.G) (r s : Qubit) :
      ∃ v, siteBProbeOperator (ketBra ψ ψ) g r s = Matrix.diagonal v := by
    refine ⟨fun i => siteBProbeOperator (ketBra ψ ψ) g r s i i, ?_⟩
    ext i j
    by_cases he : i = j
    · subst j
      simp
    · rw [Matrix.diagonal_apply_ne _ he, pure_site_probe_gram]
      exact ctx_pure_slice_connected_ge3_gram_diag ctx H hH hDiag hNe hKern c hCard
        ψ hψ τ hTr hω' g hg s r i j he
  intro g hg r s
  obtain ⟨v,hv⟩ := hDiagProbe g hg r s
  have hEdge (i j : Qubit × B) (he : graphAdj H i j) : v i = v j := by
    obtain ⟨V,k,hMemV,hi,hj⟩ := hOverlap i j he
    obtain ⟨u,hu⟩ := hDiagProbe _ (admitted_mediator_transport_mul ctx g hg V hMemV) r s
    rw [pure_probe_after_mediator_transport, hv] at hu
    have hUV : V * Vᴴ = 1 := by
      have hUnit := localLiftA_unitary_left _ (ctx.hG_unit _ hMemV).1
      have hK : ((1 : CMatrix Qubit Qubit) ⊗ₖ V)ᴴ * ((1 : CMatrix Qubit Qubit) ⊗ₖ V) =
          (1 : CMatrix Qubit Qubit) ⊗ₖ (Vᴴ * V) := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
          Matrix.one_mul]
      rw [hK] at hUnit
      apply mul_eq_one_comm.mp
      ext a b
      have h := congrFun (congrFun hUnit (0,a)) (0,b)
      by_cases hab : a = b <;> simp_all [Matrix.kroneckerMap_apply, Matrix.one_apply]
    have hInter : Matrix.diagonal v * V = V * Matrix.diagonal u := by
      rw [← hu, Matrix.mul_assoc Vᴴ, ← Matrix.mul_assoc V Vᴴ, hUV, Matrix.one_mul]
    have hAt (p : Qubit × B) (hp : V p k ≠ 0) : v p = u k := by
      have h := congrFun (congrFun hInter p) k
      simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
      exact mul_right_cancel₀ hp (h.trans (mul_comm _ _))
    exact (hAt i hi).trans (hAt j hj).symm
  let i₀ : Qubit × B := Classical.arbitrary _
  have hConst (j : Qubit × B) : v j = v i₀ := by
    induction hConn i₀ j with
    | refl => rfl
    | @tail k l _ he ih => exact (hEdge k l he).symm.trans ih
  refine ⟨v i₀, ?_⟩
  rw [hv]
  ext i j
  by_cases he : i = j
  · subst j
    simpa using hConst i
  · simp [he]

theorem ctx_two_pure_slices_not_gie_of_shared_transports
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (hOdd : ¬ ∃ f : (Qubit × B) → Bool, ∀ i j, graphAdj H i j → f i ≠ f j)
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → Qubit → ℂ) (hψ : ∀ j, ∑ r, star (ψ j r) * ψ j r = 1)
    (τ : Qubit → CMatrix Qubit Qubit) (hτ : ∀ j, (τ j).PosSemidef)
    (hIndep : ∀ x y : ℂ, x • τ 0 + y • τ 1 = 0 → x = 0 ∧ y = 0)
    (hω : ctx.ω.matrix = ∑ j : Qubit, ketBra (ψ j) (ψ j) ⊗ₖ τ j)
    (phase : (Qubit × B) → ℂ)
    (hPhaseMem : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ Matrix.diagonal phase) ∈ ctx.G)
    (i j k l : Qubit × B) (hij : H i j ≠ 0) (hkl : H k l ≠ 0)
    (hPhase : star (phase i) * phase j ≠ star (phase k) * phase l)
    (d : (Qubit × B) → ℂ) (γ : ℂ) (hγ : γ ≠ 0)
    (hF : (Matrix.diagonal d + γ • H).IsHermitian)
    (hSq : (Matrix.diagonal d + γ • H) * (Matrix.diagonal d + γ • H) = 1)
    (hFMem : localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ (Matrix.diagonal d + γ • H)) ∈ ctx.G)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_two_pure_slices_ppt_of_shared_transports ctx H hH hDiag hNe hConn hOdd hKern
    ψ hψ τ hτ hIndep hω phase hPhaseMem i j k l hij hkl hPhase d γ hγ hF hSq hFMem
    word hMem ρ.matrix ρ.positive

theorem ctx_pure_product_not_gie_of_overlapping_mediator_transports
    (m : ConcreteSemantics.Model) (ctx : QuantumContext B)
    (H : CMatrix (Qubit × B) (Qubit × B)) (hH : H.IsHermitian)
    (hDiag : ∀ i, H i i = 0) (hNe : H ≠ 0) (hConn : IsConnectedGraph H)
    (c : GraphComp H hH) (hCard : 3 ≤ Fintype.card {i : Qubit × B // compOf H hH i = c})
    (hKern : ∀ X, InQuantumShadowKernel ctx.ω.matrix ctx.T X ↔
      (∀ i, X i i = 0) ∧ Matrix.trace (H * X) = 0)
    (ψ : Qubit → ℂ) (hψ : ∑ r, star (ψ r) * ψ r = 1)
    (τ : CMatrix Qubit Qubit) (hτ : τ.PosSemidef) (hTr : τ.trace = 1)
    (hω : ctx.ω.matrix = ketBra ψ ψ ⊗ₖ τ)
    (hOverlap : ∀ i j, graphAdj H i j →
      ∃ (V : CMatrix (Qubit × B) (Qubit × B)) (k : Qubit × B),
        localLiftA ((1 : CMatrix Qubit Qubit) ⊗ₖ V) ∈ ctx.G ∧ V i k ≠ 0 ∧ V j k ≠ 0)
    (word : List (LocalLetter B)) (hMem : ∀ l ∈ word, l.toMatrix ∈ ctx.G)
    (ρ : Density (Qubit × B))
    (hOut : (nativeOutput m.core m.point).marginalRight.matrix =
      partialTraceRight (localCircuit word * (ctx.ω.matrix ⊗ₖ ρ.matrix) * (localCircuit word)ᴴ)) :
    ¬ thresholdCompatible .pos (entanglementSignal m) (1 / 100) (1 / 1000) := by
  apply HeadlineShadowGQuantumB2R3.not_gie_of_ppt_return m
  rw [hOut]
  exact ctx_pure_product_ppt_of_overlapping_mediator_transports ctx H hH hDiag hNe hConn c hCard
    hKern ψ hψ τ hτ hTr hω hOverlap
    word hMem ρ.matrix ρ.positive

end SixBirdsQGGR.Verdict.HeadlineShadowGQuantumB2Ge3Uncond
